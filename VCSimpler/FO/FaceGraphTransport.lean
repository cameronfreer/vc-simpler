module

public import VCSimpler.FO.FaceGraphUnused
public import VCSimpler.FO.AuxiliarySystemIso

/-! # Survivor systems over the named part

An embedding whose range contains all true relation tuples induces a
bijection on runs. For finite readings, the lists of an edge lift through
the embedding and the row outputs are threshold values. Hence the induced
bijection on points preserves every chart.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceGraph

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset UnsignedCode Survival
open scoped Classical

variable {M N : Type} [lang.Structure M] [lang.Structure N] (e : M ↪[lang] N)
  {p : ℕ → M} {q : ℕ → N} {n : ℕ}

private theorem unary (s : lang.Relations 1) (x : M) :
    RelMap s ![e x] ↔ RelMap s ![x] := by
  have eq : e ∘ ![x] = ![e x] := by funext i; fin_cases i; rfl
  rw [← eq,e.map_rel]

private theorem binary (s : lang.Relations 2) (x y : M) :
    RelMap s ![e x,e y] ↔ RelMap s ![x,y] := by
  have eq : e ∘ ![x,y] = ![e x,e y] := by funext i; fin_cases i <;> rfl
  rw [← eq,e.map_rel]

theorem path_iff : MarkedPath (e ∘ p) ↔ MarkedPath p :=
  ⟨fun h => ⟨fun i => (unary e (markSymbol i) _).mp (h.marked i),
    fun i => (binary e (parentSymbol i) _ _).mp (h.parent i)⟩,
   fun h => ⟨fun i => (unary e (markSymbol i) _).mpr (h.marked i),
    fun i => (binary e (parentSymbol i) _ _).mpr (h.parent i)⟩⟩

theorem Supported.path {e : M ↪[lang] N} (h : Supported e) (hq : MarkedPath q) :
    ∃ p, e ∘ p = q := by
  choose p hp using fun i => h (markSymbol i) ![q i] (hq.marked i) 0
  exact ⟨p,funext hp⟩

private theorem value (l : OrderLaws M) (m : OrderLaws N) (i : ℕ) :
    e (l.value i) = m.value i :=
  (m.threshold_iff _ _).mp ((unary e (thresholdSymbol i) _).mpr (l.threshold_value i))

theorem Supported.cofinal_iff {e : M ↪[lang] N} (h : Supported e)
    (l : OrderLaws M) (m : OrderLaws N) : l.Cofinal ↔ m.Cofinal := by
  constructor
  · intro co y hy
    obtain ⟨x,rfl⟩ : y ∈ Set.range e := h SortTag.order.symbol ![y] hy 0
    obtain ⟨i,hi⟩ := co x ((unary e SortTag.order.symbol x).mp hy)
    refine ⟨i,?_⟩
    rw [← value e l m]
    exact fun ht => hi ((binary e ltSymbol _ _).mp ht)
  · intro co x hx
    obtain ⟨i,hi⟩ := co (e x) ((unary e SortTag.order.symbol x).mpr hx)
    rw [← value e l m] at hi
    exact ⟨i,fun ht => hi ((binary e ltSymbol _ _).mpr ht)⟩

variable [NeZero n]

private theorem defined {z : M} {a : Fin (width n) → M} {b : Fin (width (n+1)) → M} :
    DefinedTransfer n (e z) (e ∘ a) (e ∘ b) ↔ DefinedTransfer n z a b := by
  have eq : transferPack n (e z) (e ∘ a) (e ∘ b) = e ∘ transferPack n z a b := by
    funext i
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;> simp [transferPack]
    | right i => simp [transferPack]
  unfold DefinedTransfer transfer
  rw [eq,e.map_rel]
  exact and_congr_right fun _ => not_congr ⟨fun h => funext fun i =>
    e.injective (congrFun h i),fun h => by rw [h]; rfl⟩

private theorem row (a : Fin n → Fin (width n) → M) (x y : M) :
    Row n (fun i => e ∘ a i) (e x) (e y) ↔ Row n a x y := by
  have eq : ForRule.pack .factorial (fun i => e ∘ a i) (e x) (e y) =
      e ∘ ForRule.pack .factorial a x y := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [ForRule.pack,Function.uncurry]
    | right i => by_cases h : i = 0 <;> simp [ForRule.pack,h]
  unfold Row
  rw [eq,e.map_rel]

variable [DecidableEq M] [DecidableEq N]

private abbrev push (A : Finset M) := A.map e.toEmbedding

private theorem push_list {k} (a : Fin k → M) :
    univ.image (e ∘ a) = push e (univ.image a) := by
  ext y
  simp only [push,mem_map,mem_image,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩,fun ⟨x,⟨i,h⟩,hx⟩ => ⟨i,h.symm ▸ hx⟩⟩

omit [DecidableEq M] in
private theorem pull_list {k} {a : Fin k → N} {A : Finset M}
    (h : univ.image a ⊆ push e A) : ∃ b, e ∘ b = a := by
  choose b _ hb using fun i => mem_map.mp (h (mem_image_of_mem a (mem_univ i)))
  exact ⟨b,funext hb⟩

private theorem moves_iff {z : M} {A B : Finset M} :
    Moves n (e z) (push e A) (push e B) ↔ Moves n z A B := by
  constructor
  · rintro ⟨a,b,d,ha,hb⟩
    obtain ⟨a,rfl⟩ := pull_list e ha.subset
    obtain ⟨b,rfl⟩ := pull_list e hb.subset
    rw [push_list] at ha hb
    exact ⟨a,b,(defined e).mp d,map_injective e.toEmbedding ha,map_injective e.toEmbedding hb⟩
  · rintro ⟨a,b,d,rfl,rfl⟩
    exact ⟨_,_,(defined e).mpr d,push_list e a,push_list e b⟩

private def run (r : Run p) : Run (e ∘ p) where
  edge i := push e (r.edge i)
  follows i h := (moves_iff e).mpr (r.follows i h)

private theorem meet {r s : Run p} : (run e r).meet (run e s) ↔ r.meet s :=
  ⟨fun ⟨i,eq⟩ => ⟨i,map_injective e.toEmbedding eq⟩,
    fun ⟨i,eq⟩ => ⟨i,congrArg (push e) eq⟩⟩

variable {e} (h : Supported e) (K : Laws N)

include h K in
private theorem onto : Function.Surjective (run e (p := p)) := by
  intro r
  have each (i) : ∃ A, push e A = r.edge i := by
    obtain ⟨a,ha,eq⟩ := (r.follows.tail (Nat.zero_le i)).listed K
    choose b hb using fun j => h (SortTag.vertices i).symbol ![a j] (ha.2.1 j) 0
    have back : e ∘ b = a := funext hb
    exact ⟨univ.image b,by rw [← push_list,back,eq]⟩
  choose A ha using each
  have f : Follows p A 0 := by
    intro i hi
    apply (moves_iff e).mp
    rw [ha,ha]
    exact r.follows i hi
  refine ⟨⟨A,f⟩,?_⟩
  cases r
  unfold run
  congr 1
  exact funext ha

private noncomputable def points (L : Laws M) (h : Supported e) :
    Point L p ≃ Point K (e ∘ p) :=
  Equiv.ofBijective (Quotient.map (run e) (fun _ _ r => (meet e).mpr r)) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ r =>
        induction y using Quotient.inductionOn with
        | _ s =>
          intro eq
          exact Quotient.sound ((meet e (r := r) (s := s)).mp (Quotient.exact eq))
    · intro y
      induction y using Quotient.inductionOn with
      | _ s =>
        obtain ⟨r,rfl⟩ := onto h K s
        exact ⟨point L r,rfl⟩)

variable (e) {l : LocalLaws M} (m : LocalLaws N) {U A : Finset M}

private theorem edge (hA : A ∈ edgesOn l n U) :
    push e A ∈ edgesOn m n (push e U) := by
  obtain ⟨sub,a,ha,rfl⟩ := (mem_edgesOn l).mp hA
  refine (mem_edgesOn m).mpr ⟨map_subset_map.mpr sub,e ∘ a,?_,push_list e a⟩
  unfold MapClause.EdgeAt
  rw [← value e l.order m.order]
  exact (row e (fun _ : Fin n => a) _ _).mpr ha

private noncomputable def edges (l : LocalLaws M) (U : Finset M) :
    ↥(edgesOn l n U) ≃ ↥(edgesOn m n (push e U)) :=
  Equiv.ofBijective (fun A => ⟨_,edge e m A.property⟩) (by
    constructor
    · exact fun _ _ eq => Subtype.ext (map_injective e.toEmbedding (congrArg Subtype.val eq))
    · rintro ⟨B,hB⟩
      obtain ⟨sub,a,ha,rfl⟩ := (mem_edgesOn m).mp hB
      obtain ⟨b,rfl⟩ := pull_list e sub
      rw [push_list] at sub
      unfold MapClause.EdgeAt at ha
      rw [← value e l.order m.order] at ha
      have hb := (row e (fun _ : Fin n => b) _ _).mp ha
      exact ⟨⟨_,(mem_edgesOn l).mpr ⟨map_subset_map.mp sub,b,hb,rfl⟩⟩,
        Subtype.ext (push_list e b).symm⟩)

private theorem union {k} (B : Finset (Fin k)) (f : Fin k → Finset M) :
    B.biUnion (fun i => push e (f i)) = push e (B.biUnion f) := by
  ext y
  simp only [mem_biUnion,push,mem_map]
  exact ⟨fun ⟨i,hi,x,hx,eq⟩ => ⟨x,⟨i,hi,hx⟩,eq⟩,
    fun ⟨x,⟨i,hi,hx⟩,eq⟩ => ⟨i,hi,x,hx,eq⟩⟩

private noncomputable def decoding (D : DecodedBlock l n U) : DecodedBlock m n (push e U) where
  k := D.k
  bound := D.bound
  p := D.p
  admissible := D.admissible
  edge := D.edge.trans (edges e m l U)
  part B := by
    change D.p.part B ↔ ∀ i, push e (D.edge i).val ⊆
      B.biUnion (fun j => push e (D.edge j).val) → i ∈ B
    rw [union e B (fun j => (D.edge j).val)]
    simp only [push,map_subset_map,D.part]
  size B h := by
    change (B.biUnion (fun j => push e (D.edge j).val)).card = _
    rw [union e B (fun j => (D.edge j).val),push,card_map]
    exact D.size B h
  read b a ha u v := by
    change ∀ i, univ.image (a i) = push e (D.edge (b i)).val at ha
    choose a' back using fun i => pull_list e (ha i).subset
    have lift (i) : univ.image (a' i) = (D.edge (b i)).val := by
      apply map_injective e.toEmbedding
      exact (push_list e (a' i)).symm.trans (by rw [back,ha])
    have test (i j : ℕ) :
        Row n a (m.order.value i) (m.order.value j) ↔
        m.order.value i = m.order.value (D.p.grade (TableCode.mask b)) ∧
          m.order.value j = m.order.value (D.p.row (TableCode.mask b) (b 0)) := by
      rw [← funext back]
      simp only [← value e l.order m.order,row,D.read b a' lift,e.injective.eq_iff]
    constructor
    · intro r
      have typed := m.typing _ _ _ _ r
      obtain ⟨i,_,_,hu⟩ := typed.grade
      obtain ⟨j,_,_,hv⟩ := typed.entry
      rw [(m.order.threshold_iff _ _).mp hu,(m.order.threshold_iff _ _).mp hv] at r ⊢
      exact (test i j).mp r
    · rintro ⟨rfl,rfl⟩
      exact (test _ _).mpr ⟨rfl,rfl⟩

variable {L : Laws M} {k : ℕ}

private theorem reads {r : Fin k → Run p} {t : Data (Fin k)} {i : ℕ} (hr : Reads L r t i) :
    Reads K (run e ∘ r) t i := by
  obtain ⟨W,D,g,onto,hg⟩ := hr
  exact ⟨_,decoding e K.toLocalLaws D,g,onto,fun x => congrArg (push e) (hg x)⟩

variable {e K}

/-- The common named part determines the entire survivor system,
including all grades and rows. -/
theorem Supported.system_iso (h : Supported e)
    (c : L.order.Cofinal) (d : K.order.Cofinal)
    (hp : MarkedPath p) (hq : MarkedPath (e ∘ p)) :
    Nonempty (Unsigned.System.Iso (system (l := L) c hp) (system (l := K) d hq)) := by
  refine ⟨Unsigned.Atlas.systemIso (atlas (l := L) c hp) (atlas (l := K) d hq)
    (points K L h) ?_⟩
  intro n f t ht
  obtain ⟨adm,r,hr,i,hi⟩ := ht
  exact ⟨adm,run e ∘ r,fun x => congrArg (points K L h) (hr x),i,
    fun j hj => reads e K (hi j hj)⟩

end VCSimpler.FO.Auxiliary.FaceGraph
