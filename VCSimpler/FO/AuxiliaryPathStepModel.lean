module

public import VCSimpler.FO.AuxiliaryPathStepBlock

/-! # A prescribed selector at one transition of an unmarked structure -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PathStep

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset UnsignedCode
open TableCode (mask)

variable {M : Type} [lang.Structure M] [DecidableEq M] {n k m : ℕ} [NeZero n]
  {l : Auxiliary.Laws M} {p : Data (Fin k)}

variable (D : Block l n p) (E : Block l (n+1) p) (z : M)

/-- All copies of a listed edge have the same output support. Every
other listed edge receives the constant tuple. -/
def action (x : M) (a : Fin (width n) → M) (y : Fin (width (n+1)) → M) : Prop :=
  Node n x ∧ MapClause.EdgeAt n a (l.order.value 1) ∧
    ((∃ i, univ.image a = D.edge i ∧ univ.image y = E.edge i) ∨
      ((∀ i, univ.image a ≠ D.edge i) ∧ y = fun _ => x))

/-- Preserve the unary and ternary relations by definition. -/
def edit : ℕ → Prop → Prop → Prop
  | 1, old, _ | 3, old, _ => old
  | _, _, new => new

private theorem same (i : ℕ) (a : Prop) : edit i a a = a := by
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

private theorem large {i : ℕ} (hi : 3 < i) (a b : Prop) : edit i a b = b := by
  match i with
  | 0 | 1 | 2 | 3 => omega
  | _+4 => rfl

def update {i : ℕ} (v : Fin i → M) (old : Prop) : UnsignedCode.Symbol → Prop
  | ⟨j+2,.inr .parent⟩ => if j+1 = n then ∃ x, Node n x ∧ HEq v ![x,z] else old
  | ⟨j+2,.inr .transport⟩ => if j+1 = n then
      ∃ x a y, action D E x a y ∧ HEq v (transferPack n x a y) else old
  | _ => old

/-- Only the parent and transfer relations of level n are changed.
We will use a finite restriction containing exactly one node at that level. -/
@[instance_reducible] def model : lang.Structure M where
  RelMap {i} r v := edit i (RelMap r v) (update D E z v (RelMap r v) r.val)

theorem par (i : ℕ) (x y : M) :
    @Parent M (model D E z) i x y ↔
      if i+1 = n then Node n x ∧ y = z else Parent i x y := by
  change (if i+1 = n then ∃ w, Node n w ∧ HEq ![x,y] ![w,z] else Parent i x y) ↔ _
  split
  · constructor
    · rintro ⟨w,hw,e⟩
      have eq := eq_of_heq e
      obtain rfl : x = w := congrFun eq 0
      exact ⟨hw,congrFun eq 1⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,a,HEq.rfl⟩
  · rfl

omit [NeZero n] in
private theorem unpack {α : Type} {x w : α} {a b : Fin (width n) → α}
    {y r : Fin (width (n+1)) → α}
    (e : transferPack n x a y = transferPack n w b r) : x = w ∧ a = b ∧ y = r := by
  refine ⟨?_, funext fun i => ?_, funext fun i => ?_⟩
  · simpa [transferPack] using congrFun e (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))
  · simpa [transferPack] using congrFun e (Fin.castAdd _ (Fin.natAdd 1 i))
  · simpa [transferPack] using congrFun e (Fin.natAdd _ i)

variable [NeZero m]

private theorem tr (x : M) (a : Fin (width m) → M) (y : Fin (width (m+1)) → M) :
    @transfer M (model D E z) m _ x a y ↔ if m = n then
      ∃ w b r, action D E w b r ∧ HEq (transferPack m x a y) (transferPack n w b r)
    else transfer m x a y := by
  have hi : 3 < 1 + width m + width (m+1) := by
    have h : 0 < width m := Nat.mul_pos (NeZero.pos _) (Nat.factorial_pos _)
    have j : m+1 ≤ width (m+1) := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    have := NeZero.ne m
    omega
  change edit _ _ _ ↔ _
  rw [large hi]
  cases m with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ j => rfl

theorem tr_new (x : M) (a : Fin (width n) → M) (y : Fin (width (n+1)) → M) :
    @transfer M (model D E z) n _ x a y ↔ action D E x a y := by
  rw [tr, ite_eq_left rfl]
  refine ⟨?_,fun h => ⟨_,_,_,h,HEq.rfl⟩⟩
  rintro ⟨w,b,r,h,e⟩
  obtain ⟨rfl,rfl,rfl⟩ := unpack (eq_of_heq e)
  exact h

theorem tr_old (ne : m ≠ n) (x : M) (a : Fin (width m) → M) (y : Fin (width (m+1)) → M) :
    @transfer M (model D E z) m _ x a y ↔ transfer m x a y := by
  rw [tr,ite_eq_right ne]

theorem row (a : Family m (width m) M) (u v : M) :
    @Row M (model D E z) m _ a u v ↔ Row m a u v := by
  have eq (b : Prop) : update D E z (ForRule.pack .factorial a u v) b
      (ForRule.tableSymbol .factorial m).val = b := by
    cases m with
    | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
    | succ m => cases m <;> rfl
  change edit _ _ _ ↔ _
  rw [eq,same]
  rfl

theorem nodes (hz : Node (n-1) z) : @NodeLaws M (model D E z) := by
  have d := l.nodes
  refine @NodeLaws.mk M (model D E z) ?_ ?_ d.similarity_typed d.similarity d.symm d.floor d.ultrametric ?_
  · intro i x y h
    rw [par] at h
    split at h
    · next e =>
      subst n
      obtain ⟨t,rfl⟩ := h
      exact ⟨t,hz⟩
    · exact d.parent_typed _ _ _ h
  · intro i x h
    simp only [par]
    by_cases e : i+1 = n
    · subst n
      simp only
      exact ⟨z,⟨h,rfl⟩,fun _ t => t.2⟩
    · simp only [ite_eq_right e]
      exact d.parent _ _ h
  · intro i x y a b t u s q h r
    rw [par] at s q
    by_cases e : i+1 = n
    · rw [ite_eq_left e] at s q
      exact ((d.similarity_typed _ _ _ _ r).2.2.1 (s.2.trans q.2.symm)).elim
    · rw [ite_eq_right e] at s q
      exact d.monotone _ _ _ _ _ _ _ s q h r

theorem edge (a : Fin (width m) → M) (t : M) :
    @MapClause.EdgeAt M (model D E z) m _ a t ↔ MapClause.EdgeAt m a t :=
  row D E z _ _ _

omit [DecidableEq M] in
theorem listed {a : Fin (width m) → M} (l : Auxiliary.Laws M)
    (h : MapClause.EdgeAt m a (l.order.value 1)) : MapClause.Listed m a (l.order.value 1) :=
  ⟨h,(l.typing m (fun _ => a) _ _ h).vertex 0,
    (l.toLocalLaws.listed_edges (a := fun _ => a) h 0).1⟩

omit [lang.Structure M] in
private theorem image_perm {r : ℕ} (a : Fin r → M) (σ : Equiv.Perm (Fin r)) :
    univ.image (a ∘ σ) = univ.image a := by
  apply coe_injective
  rw [Survival.range_image,Survival.range_image,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]

theorem maps : @MapLaws n _ M (model D E z) := by
  refine @MapLaws.mk n _ M (model D E z) ?_ ?_ ?_ ?_
  · intro x a y h
    obtain ⟨nx,ha,out⟩ := (tr_new _ _ _ _ _ _).mp h
    refine ⟨l.order.value 1,nx,l.order.threshold_value _,?_,?_⟩
    · exact ⟨(edge _ _ _ _ _).mpr ha,(listed l ha).2⟩
    · rcases out with ⟨i,_,e⟩|⟨_,e⟩
      · exact .inr ⟨(edge _ _ _ _ _).mpr (E.edgeAt e),(listed l (E.edgeAt e)).2⟩
      · exact .inl e
  · intro x a y h σ τ
    obtain ⟨nx,ha,out⟩ := (tr_new _ _ _ _ _ _).mp h
    apply (tr_new _ _ _ _ _ _).mpr
    have hσ : MapClause.EdgeAt n (a ∘ σ) (l.order.value 1) := by
      obtain ⟨t,ht⟩ := (l.maps n).total x a _ ⟨nx,l.order.threshold_value _,ha⟩
      obtain ⟨v,_,hv,hs,_⟩ := (l.maps n).typed _ _ _ ((l.maps n).perm _ _ _ ht σ τ)
      rw [← (l.order.threshold_iff _ _).mp hv]
      exact hs.1
    refine ⟨nx,hσ,?_⟩
    rw [image_perm,image_perm]
    rcases out with a|⟨off,rfl⟩
    · exact .inl a
    · exact .inr ⟨off,rfl⟩
  · intro x a y y' h g
    obtain ⟨_,_,u⟩ := (tr_new _ _ _ _ _ _).mp h
    obtain ⟨_,_,v⟩ := (tr_new _ _ _ _ _ _).mp g
    rcases u with ⟨i,s,t⟩|⟨s,rfl⟩ <;> rcases v with ⟨j,q,r⟩|⟨q,rfl⟩
    · obtain rfl := D.valid.inj (s.symm.trans q)
      exact Survival.perm_of_image (listed l (E.edgeAt r)).2.2 (t.trans r.symm)
    · exact (q i s).elim
    · exact (s j q).elim
    · exact ⟨Equiv.refl _,rfl⟩
  · rintro x a t ⟨nx,ht,ha⟩
    obtain rfl : t = l.order.value 1 := (l.order.threshold_iff _ _).mp ht
    have sa := (edge _ _ _ _ _).mp ha
    by_cases e : ∃ i, univ.image a = D.edge i
    · obtain ⟨i,hi⟩ := e
      obtain ⟨y,hy⟩ := E.listing i
      exact ⟨y,(tr_new _ _ _ _ _ _).mpr ⟨nx,sa,.inl ⟨i,hi,hy⟩⟩⟩
    · exact ⟨_,(tr_new _ _ _ _ _ _).mpr ⟨nx,sa,.inr ⟨not_exists.mp e,rfl⟩⟩⟩

theorem defined {x a y} (t : @DefinedTransfer M (model D E z) n _ x a y) :
    ∃ i, univ.image a = D.edge i ∧ univ.image y = E.edge i :=
  ((tr_new D E z _ _ _).mp t.1).2.2.resolve_right (fun off => t.2 off.2)

theorem mapWeights (light : LightSet n (↑(univ.biUnion E.edge) : Set M)) :
    @MapWeightLaws n _ M (model D E z) := by
  intro x a b y r t u v w sv sw
  obtain ⟨i,_,hi⟩ := defined _ _ _ t
  obtain ⟨j,_,hj⟩ := defined _ _ _ u
  have sub : Set.range y ∪ Set.range r ⊆ (↑(univ.biUnion E.edge) : Set M) := by
    rw [← Survival.range_image,← Survival.range_image,hi,hj]
    exact Set.union_subset (coe_subset.mpr (subset_biUnion_of_mem _ (mem_univ _)))
      (coe_subset.mpr (subset_biUnion_of_mem _ (mem_univ _)))
  have low : Threshold 0 w := by
    rcases sw.1 with h|⟨b,hb,c,hc,q⟩
    · exact h
    · exact light _ (sub hb) _ (sub hc) _ q
  exact sv.2 _ (.inl low)

theorem blocks : @MapBlockLaws n _ M (model D E z) := by
  intro x t s a y _ ht h _
  obtain rfl : t = l.order.value 1 := (l.order.threshold_iff _ _).mp ht
  choose b ha hy using fun i => defined _ _ _ (h i)
  have nx := ((tr_new _ _ _ _ _ _).mp (h 0).1).1
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro f hf
    obtain ⟨i,hi,sub⟩ := D.select ha f ((edge _ _ _ _ _).mp hf)
    obtain ⟨g,hg⟩ := E.pick hy (D.span E _ i sub)
    exact ⟨g,(tr_new _ _ _ _ _ _).mpr ⟨nx,D.edgeAt hi,.inl ⟨i,hi,hg⟩⟩⟩
  · intro g hg
    obtain ⟨i,hi,sub⟩ := E.select hy g ((edge _ _ _ _ _).mp hg)
    obtain ⟨f,hf⟩ := D.pick ha (E.span D _ i sub)
    exact ⟨f,(tr_new _ _ _ _ _ _).mpr ⟨nx,D.edgeAt hf,.inl ⟨i,hf,hi⟩⟩⟩
  · intro i e
    rw [← Survival.range_image,← Survival.range_image,hy,hy] at e
    rw [← Survival.range_image,← Survival.range_image,ha,ha,E.valid.inj (coe_injective e)]
  · intro u v
    rw [row,row]
    exact D.rows E ha hy _ _

theorem laws (hz : Node (n-1) z) (light : LightSet n (↑(univ.biUnion E.edge) : Set M)) :
    @FiniteLaws (n+1) M (model D E z) MapBlockLaws := by
  have o := (l.finiteLaws_through (n+1)).order
  have w := l.weights
  refine @FiniteLaws.mk (n+1) M (model D E z) MapBlockLaws
    (@FiniteOrderLaws.mk _ M (model D E z) o.disjoint o.typed o.irrefl o.trans o.linear
      o.threshold_mem o.singleton o.increasing) (nodes D E z hz)
    (@WeightLaws.mk M (model D E z) w.total w.typed w.symm w.unique w.gap) ?_ ?_ ?_ ?_ ?_
  · intro i nz a u v h
    have t := l.typing i a u v ((row D E z _ _ _).mp h)
    exact @RowTyped.mk M (model D E z) i nz a u v t.vertex t.light t.grade t.entry
  · intro i j nz le x t tt li
    have eq : @readTable i j _ M (model D E z) x t = readTable x t :=
      funext fun a => funext fun u => funext fun v => propext (row D E z _ _ _)
    rw [eq]
    exact l.tables i j le x t tt li
  · intro i nz _
    by_cases e : i = n
    · subst i; exact maps D E z
    refine @MapLaws.mk i _ M (model D E z) ?_ ?_ ?_ ?_
    · simp only [MapClause.Typed,MapClause.Listed,edge,tr_old D E z e]
      exact (l.maps i).typed
    · simp only [tr_old D E z e]
      exact (l.maps i).perm
    · simp only [tr_old D E z e]
      exact (l.maps i).unique
    · simp only [MapClause.Active,edge,tr_old D E z e]
      exact (l.maps i).total
  · intro i nz _
    by_cases e : i = n
    · subst i; exact mapWeights D E z light
    simp only [MapWeightLaws,DefinedTransfer,tr_old D E z e]
    exact l.mapWeights i
  · intro i nz _
    by_cases e : i = n
    · subst i; exact blocks D E z
    simp only [MapBlockLaws,DefinedTransfer,BlockTransport,edge,tr_old D E z e,row]
    exact l.blocks i

/-- On a tuple without a top selector neither of the new relations
can occur. This also rules out old entries lost by the replacement. -/
theorem unchanged {i : ℕ} (r : lang.Relations i) (v : Fin i → M)
    (off : ∀ j, ¬ Node n (v j)) : (model D E z).RelMap r v ↔ RelMap r v := by
  rcases r with ⟨⟨j,s⟩,rfl⟩
  match j, s with
  | 0, _ | 1, _ | _+2, .inl _ => exact iff_of_eq (same _ _)
  | i+2, .inr .parent =>
    change Fin 2 → M at v
    have hv : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
    rw [hv]
    change @Parent M (model D E z) i (v 0) (v 1) ↔ Parent i (v 0) (v 1)
    rw [par]
    split
    · next e =>
      subst n
      exact ⟨fun h => (off (0 : Fin 2) h.1).elim,fun h => (off (0 : Fin 2) (l.nodes.parent_typed _ _ _ h).1).elim⟩
    · rfl
  | i+2, .inr .transport =>
    obtain ⟨x,a,y,rfl⟩ := exists_transferPack (i+1) v
    change @transfer M (model D E z) (i+1) _ x a y ↔ transfer (i+1) x a y
    by_cases e : i+1 = n
    · subst n
      have nx : ¬ Node (i+1) x := by
        simpa [transferPack] using off (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))
      rw [tr_new]
      exact ⟨fun h => (nx h.1).elim,fun h =>
        (nx ((l.maps _).typed _ _ _ h).choose_spec.1).elim⟩
    exact tr_old _ _ _ e _ _ _

end VCSimpler.FO.Auxiliary.PathStep
