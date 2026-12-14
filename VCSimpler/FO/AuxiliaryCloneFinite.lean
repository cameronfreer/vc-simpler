module

public import VCSimpler.FO.AuxiliaryClone
public import VCSimpler.FO.AuxiliaryFinite
public import VCSimpler.FO.AuxiliaryFiniteClosure
public import VCSimpler.FO.AuxiliaryBlockMaps

/-! # Finite unmarked path copies with everywhere undefined maps -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Clone.Finite

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure MapClause
open UnsignedCode.ForRule (tableSymbol pack)

variable {M : Type} [lang.Structure M] {h n k : ℕ}

class Parameters (M : Type) (h : ℕ) where
  path : ℕ → M
  cut : M

variable [P : Parameters M h]

def added (P : Parameters M h) (r : lang.Relations k) (v : Fin k → Carrier M h) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (j : Fin (h+1)) (b : Fin (width m) → M),
    j.val = m ∧ r.val = (transferSymbol m).val ∧
    HEq v (transferPack m (.inr j : Carrier M h) (Sum.inl ∘ b) (fun _ => .inr j)) ∧
    ∃ y, transfer m (P.path m) b y

/-- Small arities are exactly the node extension. At higher arities add
only the undefined output on each input of the corresponding old node. -/
@[instance_reducible] def model (P : Parameters M h) : lang.Structure (Carrier M h) where
  RelMap {k} r a := if 3 < k then
    (∃ b : Fin k → M, a = Sum.inl ∘ b ∧ RelMap r b) ∨ added P r a
    else (Clone.model h P.path P.cut).RelMap r a

local instance instModel : lang.Structure (Carrier M h) := model P

theorem nodes (p : Path h P.path) (O : FiniteOrderLaws (h+1) M) (N : NodeLaws M)
    (hd : InOrder P.cut) (floor : ∀ t, Threshold 0 t → ¬ Below P.cut t) :
    NodeLaws (Carrier M h) := by
  have A := Clone.nodeLaws p ⟨O.typed, O.irrefl, O.trans, O.linear⟩ N hd floor
  cases A
  constructor <;> assumption

theorem order (O : FiniteOrderLaws (h+1) M) : FiniteOrderLaws (h+1) (Carrier M h) := by
  have C := cutOrder h P.path P.cut ⟨O.typed, O.irrefl, O.trans, O.linear⟩
  obtain ⟨ty, ir, tr, li⟩ := C
  refine ⟨?_, ty, ir, tr, li, ?_, ?_, ?_⟩
  · intro s t ne a hs ht
    cases a with
    | inl x =>
      have e (s : SortTag) : InSort s (.inl x : Carrier M h) ↔ InSort s x := by
        have eq : (Sum.inl ∘ ![x] : Fin 1 → Carrier M h) = ![.inl x] := by
          funext j
          rw [Subsingleton.elim j 0]
          rfl
        unfold InSort
        rw [← eq]
        exact old_rel h P.path P.cut _ _
      exact O.disjoint _ _ ne x ((e s).mp hs) ((e t).mp ht)
    | inr j =>
      exact ne (((fresh_sort P.path P.cut _ _).mp hs).trans
        ((fresh_sort P.path P.cut _ _).mp ht).symm)
  · intro i a ha
    obtain ⟨x, rfl, hx⟩ := (threshold_iff P.path P.cut _ _).mp ha
    exact (inOrder_old h P.path P.cut _).mpr (O.threshold_mem _ _ hx)
  · intro i hi
    obtain ⟨x, hx, ux⟩ := O.singleton i hi
    refine ⟨.inl x, (threshold_iff P.path P.cut _ _).mpr ⟨x, rfl, hx⟩, ?_⟩
    intro a ha
    obtain ⟨y, rfl, hy⟩ := (threshold_iff P.path P.cut _ _).mp ha
    exact congrArg Sum.inl (ux _ hy)
  · intro i hi a b ha hb
    obtain ⟨x, rfl, hx⟩ := (threshold_iff P.path P.cut _ _).mp ha
    obtain ⟨y, rfl, hy⟩ := (threshold_iff P.path P.cut _ _).mp hb
    exact (below_old h P.path P.cut _ _).mpr (O.increasing _ hi _ _ hx hy)

private theorem small {r : lang.Relations k} {a : Fin k → Carrier M h} (hk : k ≤ 3)
    (no : ¬ extra h P.path P.cut k r a) (ha : RelMap r a) :
    ∀ i, (a i).isLeft = true := by
  change (if 3 < k then _ else _) at ha
  rw [ite_eq_right (by omega)] at ha
  exact (ha.resolve_right no).1

private theorem big {r : lang.Relations k} {a : Fin k → Carrier M h} (hk : 3 < k) :
    RelMap r a ↔ (∃ b : Fin k → M, a = Sum.inl ∘ b ∧ RelMap r b) ∨ added P r a := by
  change (if 3 < k then _ else _) ↔ _
  rw [ite_eq_left hk]

private theorem src (n : ℕ) [NeZero n] : (transferSymbol n).val.1 = n+1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ => rfl

private theorem large (n : ℕ) [NeZero n] : 3 < 1 + width n + width (n+1) := by
  have hn := NeZero.pos n
  have a : 0 < width n := Nat.mul_pos hn (Nat.factorial_pos _)
  have b : n+1 ≤ width (n+1) := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  omega

private theorem first {α : Type} (n : ℕ) (z : α) (a : Fin (width n) → α)
    (y : Fin (width (n+1)) → α) :
    transferPack n z a y (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1))) = z := by
  simp [transferPack]

theorem old (r : lang.Relations k) (a : Fin k → M) :
    RelMap r (Sum.inl ∘ a : Fin k → Carrier M h) ↔ RelMap r a := by
  by_cases hk : 3 < k
  · rw [big hk]
    refine ⟨?_, fun ha => .inl ⟨a, rfl, ha⟩⟩
    rintro (⟨b, e, hb⟩|⟨m, nz, j, b, _, er, e, _⟩)
    · have eq : a = b := funext fun i => Sum.inl.inj (congrFun e i)
      exact eq.symm ▸ hb
    · have ek : k = 1 + width m + width (m+1) := by
        rw [← r.property, er, (transferSymbol m).property]
      subst k
      have f := congrFun (eq_of_heq e) (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))
      rw [first] at f
      cases f
  · change (if 3 < k then _ else _) ↔ _
    rw [ite_eq_right hk]
    exact old_rel h P.path P.cut r a

omit [lang.Structure M] P in
private theorem left {x : Carrier M h} (a : x.isLeft = true) : ∃ b, x = .inl b := by
  cases x <;> simp_all

theorem vertex (n : ℕ) (x : Carrier M h) :
    Vertex n x ↔ ∃ b, x = .inl b ∧ Vertex n b := by
  cases x with
  | inl x =>
    have eq : (Sum.inl ∘ ![x] : Fin 1 → Carrier M h) = ![.inl x] := by
      funext j
      rw [Subsingleton.elim j 0]
      rfl
    simp only [Sum.inl.injEq, exists_eq_left']
    unfold Vertex InSort
    rw [← eq, old]
  | inr j =>
    simp only [reduceCtorEq, false_and, exists_false]
    exact iff_false_intro fun a => by cases (fresh_sort P.path P.cut _ _).mp a

theorem wt (n : ℕ) (x y u : M) :
    Weight n (.inl x : Carrier M h) (.inl y) (.inl u) ↔ Weight n x y u := by
  have e : (Sum.inl ∘ ![x,y,u] : Fin 3 → Carrier M h) = ![.inl x,.inl y,.inl u] := by
    funext i
    fin_cases i <;> rfl
  unfold Weight
  rw [← e, old]

private theorem wt_inv {x y u : Carrier M h} (a : Weight n x y u) :
    ∃ b c t, x = .inl b ∧ y = .inl c ∧ u = .inl t ∧ Weight n b c t := by
  have no : ¬ extra h P.path P.cut 3 (weightSymbol n) ![x,y,u] := by
    intro e
    cases x <;> cases y <;> cases u <;> first
      | exact False.elim e
      | cases n <;> have b := congrArg Subtype.val e.1 <;> cases b
  have le := small (by decide) no a
  obtain ⟨b, hb⟩ := left (le 0)
  obtain ⟨c, hc⟩ := left (le 1)
  obtain ⟨t, ht⟩ := left (le 2)
  change x = _ at hb
  change y = _ at hc
  change u = _ at ht
  subst x y u
  exact ⟨b,c,t,rfl,rfl,rfl,(wt _ _ _ _).mp a⟩

theorem th (n : ℕ) (x : M) : Threshold n (.inl x : Carrier M h) ↔ Threshold n x := by
  have e := threshold_iff P.path P.cut n (.inl x : Carrier M h)
  simp only [Sum.inl.injEq, exists_eq_left'] at e
  exact e

theorem weights (W : WeightLaws M) : WeightLaws (Carrier M h) := by
  constructor
  · intro i a b ha hb ne
    obtain ⟨x,rfl,hx⟩ := (vertex _ _).mp ha
    obtain ⟨y,rfl,hy⟩ := (vertex _ _).mp hb
    obtain ⟨u,hu⟩ := W.total i x y hx hy (fun e => ne (congrArg Sum.inl e))
    exact ⟨.inl u, (wt _ _ _ _).mpr hu⟩
  · intro i a b t s
    obtain ⟨x,y,u,rfl,rfl,rfl,w⟩ := wt_inv s
    obtain ⟨hx,hy,ne,hu⟩ := W.typed _ _ _ _ w
    exact ⟨(vertex _ _).mpr ⟨_,rfl,hx⟩, (vertex _ _).mpr ⟨_,rfl,hy⟩,
      fun e => ne (Sum.inl.inj e), (inOrder_old h P.path P.cut _).mpr hu⟩
  · intro i a b t s
    obtain ⟨x,y,u,rfl,rfl,rfl,w⟩ := wt_inv s
    exact (wt _ _ _ _).mpr (W.symm _ _ _ _ w)
  · intro i a b t q s r
    obtain ⟨x,y,u,rfl,rfl,rfl,w⟩ := wt_inv s
    obtain ⟨_,_,v,e,f,rfl,w'⟩ := wt_inv r
    cases e
    cases f
    exact congrArg Sum.inl (W.unique _ _ _ _ _ w w')
  · intro i a b t s
    obtain ⟨x,y,u,rfl,rfl,rfl,w⟩ := wt_inv s
    rcases W.gap _ _ _ _ w with low|⟨v,hv,l⟩
    · exact .inl ((th _ _).mpr low)
    · exact .inr ⟨.inl v,(th _ _).mpr hv,(below_old h P.path P.cut _ _).mpr l⟩

variable [NeZero n]

private theorem table_left {v : Fin (n * width n + 2) → Carrier M h}
    (r : RelMap (tableSymbol .factorial n) v) : ∀ i, (v i).isLeft = true := by
  by_cases l : 3 < n * width n + 2
  · rcases (big l).mp r with ⟨b,rfl,_⟩|⟨m,nz,j,b,_,e,_⟩
    · exact fun _ => rfl
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      cases m with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m =>
        cases n with
        | zero => cases e
        | succ n =>
          have eq := congrArg Sigma.fst e
          change n + 2 = m + 2 at eq
          obtain rfl : n = m := by omega
          cases e
  · have a : 1 ≤ width n := Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos _)
    have b := Nat.le_mul_of_pos_right n a
    have c := NeZero.pos n
    obtain rfl : n = 1 := by omega
    apply small (by exact le_rfl) _ r
    intro e
    change extra h P.path P.cut 3 (tableSymbol .factorial 1) v at e
    have no (x y u : Carrier M h) :
        ¬ extra h P.path P.cut 3 (tableSymbol .factorial 1) ![x,y,u] := by
      intro s
      cases x <;> cases y <;> cases u <;> first
        | exact False.elim s
        | have f := congrArg Subtype.val s.1; cases f
    have eq : (v : Fin 3 → Carrier M h) = ![v 0,v 1,v 2] := by
      funext i
      fin_cases i <;> rfl
    rw [eq] at e
    exact no _ _ _ e

theorem row (a : Family n (width n) M) (u v : M) :
    Row n (fun i => Sum.inl ∘ a i : Family n (width n) (Carrier M h)) (.inl u) (.inl v) ↔
      Row n a u v := by
  unfold Row
  rw [← old (h := h) (tableSymbol .factorial n) (pack .factorial a u v)]
  apply iff_of_eq
  apply congrArg (RelMap _)
  funext l
  cases l using Fin.addCases with
  | left l => simp [pack, Function.uncurry]
  | right l => fin_cases l <;> simp [pack]

private theorem row_inv {a : Family n (width n) (Carrier M h)} {u v : Carrier M h}
    (r : Row n a u v) :
    ∃ b : Family n (width n) M, ∃ x y, a = (fun i => Sum.inl ∘ b i) ∧
      u = .inl x ∧ v = .inl y ∧ Row n b x y := by
  have le := table_left r
  have ha (i j) : (a i j).isLeft = true := by
    simpa only [RowTyping.pos, pack, Fin.append_left, Function.uncurry,
      Equiv.symm_apply_apply] using le (RowTyping.pos n i j)
  choose b hb using fun i j => left (ha i j)
  obtain ⟨x,hx⟩ := left (show u.isLeft = true by simpa [RowTyping.out,pack] using le (RowTyping.out n 0))
  obtain ⟨y,hy⟩ := left (show v.isLeft = true by simpa [RowTyping.out,pack] using le (RowTyping.out n 1))
  have e : a = fun i => Sum.inl ∘ b i := funext fun i => funext (hb i)
  subst a u v
  exact ⟨b,x,y,rfl,rfl,rfl,(row _ _ _).mp r⟩

theorem typing (T : RowTyping M) : RowTyping (Carrier M h) := by
  intro i nz a u v r
  obtain ⟨b,x,y,rfl,rfl,rfl,s⟩ := row_inv r
  obtain ⟨vert,light,⟨j,hj,kj,t⟩,⟨l,hl,kl,q⟩⟩ := T i b x y s
  refine ⟨fun p q => (vertex _ _).mpr ⟨_,rfl,vert p q⟩, ?_,
    ⟨j,hj,kj,(th _ _).mpr t⟩, ⟨l,hl,kl,(th _ _).mpr q⟩⟩
  intro w hw p q f g ne
  obtain ⟨u,rfl,hu⟩ := (threshold_iff P.path P.cut _ _).mp hw
  exact (wt _ _ _ _).mpr (light _ hu p q f g fun e => ne (congrArg Sum.inl e))

theorem tables (T : TableLaws admitted M) : TableLaws admitted (Carrier M h) := by
  intro i m nz bound x t ht light
  choose y hy vy using fun j => (vertex _ _).mp (light.1 j)
  choose s hs ts using fun j => (threshold_iff P.path P.cut _ _).mp (ht j)
  have ex : x = Sum.inl ∘ y := funext hy
  have et : t = Sum.inl ∘ s := funext hs
  subst x t
  have eq : readTable (Sum.inl ∘ y : Fin m → Carrier M h) (Sum.inl ∘ s) = readTable y s := by
    funext a u v
    exact propext (row (fun j => y ∘ a j) (s u) (s v))
  rw [eq]
  exact T i m bound y s ts ⟨vy,fun j k ne => (wt _ _ _ _).mp (light.2 j k ne)⟩

omit [lang.Structure M] P [NeZero n] in
private theorem packed {α β : Type} (f : α → β) (z : α) (a : Fin (width n) → α)
    (y : Fin (width (n+1)) → α) :
    transferPack n (f z) (f ∘ a) (f ∘ y) = f ∘ transferPack n z a y := by
  funext i
  cases i using Fin.addCases with
  | left i => cases i using Fin.addCases <;> simp [transferPack]
  | right i => simp [transferPack]

omit [lang.Structure M] P [NeZero n] in
private theorem unpack {α : Type} {z w : α} {a b : Fin (width n) → α}
    {y r : Fin (width (n+1)) → α}
    (e : transferPack n z a y = transferPack n w b r) : z = w ∧ a = b ∧ y = r := by
  refine ⟨?_, funext fun i => ?_, funext fun i => ?_⟩
  · simpa only [first] using congrFun e (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))
  · simpa [transferPack] using congrFun e (Fin.castAdd _ (Fin.natAdd 1 i))
  · simpa [transferPack] using congrFun e (Fin.natAdd _ i)

theorem transfer_old (x : M) (b : Fin (width n) → M) (r : Fin (width (n+1)) → M) :
    transfer n (.inl x : Carrier M h) (Sum.inl ∘ b) (Sum.inl ∘ r) ↔ transfer n x b r := by
  unfold transfer
  rw [packed, old]

theorem transfer_new (j : Fin (h+1)) (e : j.val = n) (b : Fin (width n) → M)
    (hy : ∃ y, transfer n (P.path n) b y) :
    transfer n (.inr j : Carrier M h) (Sum.inl ∘ b) (fun _ => .inr j) :=
  (big (large n)).mpr (.inr ⟨n, inferInstance, j, b, e, rfl, HEq.rfl, hy⟩)

private theorem transfer_inv {x : Carrier M h} {a : Fin (width n) → Carrier M h}
    {y : Fin (width (n+1)) → Carrier M h} (s : transfer n x a y) :
    (∃ w b r, x = .inl w ∧ a = Sum.inl ∘ b ∧ y = Sum.inl ∘ r ∧ transfer n w b r) ∨
    (∃ j b, x = .inr j ∧ a = Sum.inl ∘ b ∧ y = (fun _ => .inr j) ∧ j.val = n ∧
      ∃ r, transfer n (P.path n) b r) := by
  rcases (big (large n)).mp s with ⟨v,e,hv⟩|⟨m,nz,j,b,ej,er,eq,hy⟩
  · obtain ⟨w,b,r,rfl⟩ := exists_transferPack n v
    rw [← packed] at e
    obtain ⟨ex,ea,ey⟩ := unpack e
    exact .inl ⟨w,b,r,ex,ea,ey,hv⟩
  · have ee := congrArg Sigma.fst er
    rw [src,src] at ee
    obtain rfl := Nat.succ.inj ee
    obtain ⟨ex,ea,ey⟩ := unpack (eq_of_heq eq)
    exact .inr ⟨j,b,ex,ea,ey,ej,hy⟩

private theorem listed {a : Fin (width n) → M} {t : M} (s : Listed n a t) :
    Listed n (Sum.inl ∘ a : Fin (width n) → Carrier M h) (.inl t) :=
  ⟨(row (fun _ => a) _ _).mpr s.1,
    fun i => (vertex _ _).mpr ⟨_,rfl,s.2.1 i⟩, Sum.inl_injective.comp s.2.2⟩

omit [lang.Structure M] P in
private theorem comp_inj {α β γ : Type} {a b : α → β}
    (e : (Sum.inl ∘ a : α → β ⊕ γ) = Sum.inl ∘ b) : a = b :=
  funext fun i => Sum.inl.inj (congrFun e i)

theorem maps (p : Path h P.path) (L : MapLaws n M) : MapLaws n (Carrier M h) := by
  constructor
  · intro x a y s
    rcases transfer_inv s with ⟨w,b,r,rfl,rfl,rfl,tr⟩|⟨j,b,rfl,rfl,rfl,e,r,tr⟩
    · obtain ⟨t,hw,ht,hb,out⟩ := L.typed _ _ _ tr
      refine ⟨.inl t,(node_iff P.path P.cut _ _).mpr hw,(th _ _).mpr ht,listed hb,?_⟩
      rcases out with rfl|hy
      · exact .inl rfl
      · exact .inr (listed hy)
    · obtain ⟨t,_,ht,hb,_⟩ := L.typed _ _ _ tr
      exact ⟨.inl t,(node_iff P.path P.cut _ _).mpr e,(th _ _).mpr ht,listed hb,.inl rfl⟩
  · intro x a y s σ τ
    rcases transfer_inv s with ⟨w,b,r,rfl,rfl,rfl,tr⟩|⟨j,b,rfl,rfl,rfl,e,r,tr⟩
    · exact (transfer_old w (b ∘ σ) (r ∘ τ)).mpr (L.perm _ _ _ tr σ τ)
    · exact transfer_new j e (b ∘ σ) ⟨_,L.perm _ _ _ tr σ τ⟩
  · intro x a y y' s t
    rcases transfer_inv s with ⟨w,b,r,rfl,rfl,rfl,tr⟩|⟨j,b,rfl,rfl,rfl,e,r,tr⟩
    · rcases transfer_inv t with ⟨w',b',r',ex,ea,rfl,tr'⟩|⟨_,_,ex,_⟩
      · cases ex
        obtain rfl := comp_inj ea
        obtain ⟨τ,rfl⟩ := L.unique _ _ _ _ tr tr'
        exact ⟨τ,rfl⟩
      · cases ex
    · rcases transfer_inv t with ⟨_,_,_,ex,_⟩|⟨_,_,ex,_,rfl,_⟩
      · cases ex
      · cases ex
        exact ⟨Equiv.refl _,rfl⟩
  · rintro x a t ⟨hx,ht,ha⟩
    obtain ⟨b,u,v,ea,rfl,ev,r⟩ := row_inv ha
    cases ev
    have eq : a = Sum.inl ∘ b 0 := congrFun ea 0
    have eb : b = fun _ => b 0 := funext fun i => comp_inj ((congrFun ea i).symm.trans eq)
    rw [eb] at r
    subst a
    have hu := (th _ _).mp ht
    have hn := (node_iff P.path P.cut _ _).mp hx
    cases x with
    | inl w =>
      obtain ⟨y,hy⟩ := L.total w (b 0) u ⟨hn,hu,r⟩
      exact ⟨_,(transfer_old _ _ _).mpr hy⟩
    | inr j =>
      change j.val = n at hn
      exact ⟨_,transfer_new j hn (b 0) (L.total _ _ u ⟨p.node n (by omega),hu,r⟩)⟩

theorem defined_inv {x : Carrier M h} {a : Fin (width n) → Carrier M h}
    {y : Fin (width (n+1)) → Carrier M h} (s : DefinedTransfer n x a y) :
    ∃ w b r, x = .inl w ∧ a = Sum.inl ∘ b ∧ y = Sum.inl ∘ r ∧ DefinedTransfer n w b r := by
  rcases transfer_inv s.1 with ⟨w,b,r,rfl,rfl,rfl,tr⟩|⟨j,b,rfl,rfl,rfl,_⟩
  · refine ⟨w,b,r,rfl,rfl,rfl,tr,?_⟩
    rintro rfl
    exact s.2 rfl
  · exact (s.2 rfl).elim

private theorem setWeight_inv {l : ℕ} {a b : Fin l → M} {u : Carrier M h}
    (s : SetWeight k (Set.range (Sum.inl ∘ a) ∪ Set.range (Sum.inl ∘ b)) u) :
    ∃ x, u = .inl x ∧ SetWeight k (Set.range a ∪ Set.range b) x := by
  let S := Set.range a ∪ Set.range b
  let T : Set (Carrier M h) := Set.range (Sum.inl ∘ a) ∪ Set.range (Sum.inl ∘ b)
  have mem (x : M) : (.inl x : Carrier M h) ∈ T ↔ x ∈ S := by
    simp [T,S,Set.mem_range]
  have up (x : M) (hx : x ∈ weightValues k S) :
      (.inl x : Carrier M h) ∈ weightValues k T := by
    rcases hx with t|⟨y,hy,z,hz,w⟩
    · exact .inl ((th _ _).mpr t)
    · exact .inr ⟨_,(mem _).mpr hy,_,(mem _).mpr hz,(wt _ _ _ _).mpr w⟩
  have down : ∃ x, u = .inl x ∧ x ∈ weightValues k S := by
    rcases s.1 with t|⟨y,hy,z,hz,w⟩
    · obtain ⟨x,rfl,tx⟩ := (threshold_iff P.path P.cut _ _).mp t
      exact ⟨x,rfl,.inl tx⟩
    · obtain ⟨y',z',x,rfl,rfl,rfl,w'⟩ := wt_inv w
      exact ⟨x,rfl,.inr ⟨_,(mem _).mp hy,_,(mem _).mp hz,w'⟩⟩
  obtain ⟨x,rfl,hx⟩ := down
  exact ⟨x,rfl,hx,fun y hy l => s.2 _ (up y hy) ((below_old h P.path P.cut _ _).mpr l)⟩

theorem mapWeights (L : MapWeightLaws n M) : MapWeightLaws n (Carrier M h) := by
  intro z a b y r f g u v hu hv
  obtain ⟨x,a',y',rfl,rfl,rfl,f'⟩ := defined_inv f
  obtain ⟨w,b',r',e,rfl,rfl,g'⟩ := defined_inv g
  cases e
  obtain ⟨s,rfl,hs⟩ := setWeight_inv hu
  obtain ⟨t,rfl,ht⟩ := setWeight_inv hv
  exact fun l => L _ _ _ _ _ f' g' s t hs ht ((below_old h P.path P.cut _ _).mp l)

omit [lang.Structure M] P in
private theorem ranges {α β γ : Type} (a b : α → β) :
    Set.range (Sum.inl ∘ a : α → β ⊕ γ) = Set.range (Sum.inl ∘ b) ↔
      Set.range a = Set.range b := by
  constructor
  · intro e
    ext x
    have l := Set.ext_iff.mp e (.inl x)
    simpa [Set.mem_range] using l
  · intro e
    rw [Set.range_comp, Set.range_comp, e]

private theorem row_out {a : Family n (width n) M} {u v : Carrier M h}
    (r : Row n (fun i => Sum.inl ∘ a i) u v) : ∃ x y, u = .inl x ∧ v = .inl y := by
  obtain ⟨_,x,y,_,ex,ey,_⟩ := row_inv r
  exact ⟨x,y,ex,ey⟩

theorem blocks (L : MapBlockLaws n M) : MapBlockLaws n (Carrier M h) := by
  intro z t s a y hs ht f light
  obtain ⟨s',rfl,hs'⟩ := (threshold_iff P.path P.cut _ _).mp hs
  obtain ⟨t',rfl,ht'⟩ := (threshold_iff P.path P.cut _ _).mp ht
  choose w b r ew eb er tr using fun i => defined_inv (f i)
  have eq : z = .inl (w 0) := ew 0
  have tr' (i) : DefinedTransfer n (w 0) (b i) (r i) := by
    rw [Sum.inl.inj (eq.symm.trans (ew i))]
    exact tr i
  have ea : a = fun i => Sum.inl ∘ b i := funext eb
  have ey : y = fun i => Sum.inl ∘ r i := funext er
  subst a y z
  obtain ⟨⟨src,dst,inj⟩,rows⟩ := L _ _ _ _ _ hs' ht' tr' (fun i j ne =>
    (wt _ _ _ _).mp (light i j fun e => ne (Sum.inl.inj e)))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨q,hq⟩ := src p ((row (fun _ => Family.select b p) _ _).mp hp)
    exact ⟨q,(transfer_old _ _ _).mpr hq⟩
  · intro q hq
    obtain ⟨p,hp⟩ := dst q ((row (fun _ => Family.select r q) _ _).mp hq)
    exact ⟨p,(transfer_old _ _ _).mpr hp⟩
  · intro i e
    exact (ranges _ _).mpr (inj i ((ranges _ _).mp e))
  · intro u v
    constructor
    · intro hu
      obtain ⟨x,y,rfl,rfl⟩ := row_out (a := b) hu
      exact (row (Family.pad r) _ _).mpr ((rows x y).mp ((row b _ _).mp hu))
    · intro hu
      obtain ⟨x,y,rfl,rfl⟩ := row_out (a := Family.pad r) hu
      exact (row b _ _).mpr ((rows x y).mpr ((row (Family.pad r) _ _).mp hu))

/-- Copy a path through mathematical height h+1 over an unmarked finite
diagram. Every premise concerns the old structure. -/
theorem laws (L : FiniteLaws (h+1) M MapBlockLaws) (p : Path h P.path)
    (hd : InOrder P.cut) (floor : ∀ t, Threshold 0 t → ¬ Below P.cut t) :
    FiniteLaws (h+1) (Carrier M h) MapBlockLaws :=
  ⟨order L.order, nodes p L.order L.nodes hd floor, weights L.weights, typing L.typing,
    tables L.tables, fun n _ hn => maps p (L.maps n hn),
    fun n _ hn => mapWeights (L.mapWeights n hn), fun n _ hn => blocks (L.blocks n hn)⟩

def inclusion : M ↪[lang] Carrier M h where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_fun' := fun {_} f => nomatch f
  map_rel' := fun r a => old r a

theorem path : Path h (copy h : ℕ → Carrier M h) := by
  obtain ⟨a,b⟩ := copy_path h P.path P.cut
  exact ⟨a,b⟩

theorem similarity {i : ℕ} (hi : i ≤ h) (x u : M) :
    Similarity i (copy h i : Carrier M h) (.inl x) (.inl u) ↔ Cut i (P.path i) P.cut x u :=
  copy_similarity P.path P.cut hi x u

theorem undefined (j : Fin (h+1)) (a : Fin (width n) → Carrier M h)
    (y : Fin (width (n+1)) → Carrier M h) (hy : transfer n (.inr j) a y) :
    y = fun _ => .inr j := by
  by_contra ne
  obtain ⟨_,_,_,e,_⟩ := defined_inv (n := n) ⟨hy,ne⟩
  cases e

theorem retained (H : ∀ x : M, Retained (h+1) x) (a : Carrier M h) : Retained (h+1) a := by
  cases a with
  | inl x =>
    rcases H x with o|⟨i,hi,ni⟩|⟨i,hi,vi⟩
    · exact .inl ((inOrder_old h P.path P.cut _).mpr o)
    · exact .inr (.inl ⟨i,hi,(node_iff P.path P.cut _ _).mpr ni⟩)
    · exact .inr (.inr ⟨i,hi,(vertex _ _).mpr ⟨_,rfl,vi⟩⟩)
  | inr j => exact .inr (.inl ⟨j.val,j.isLt,(node_iff P.path P.cut _ _).mpr rfl⟩)

/-- The original diagram and every intermediate initial segment of the new
path are closed, so the additions can be made in order of level. -/
def initial (M : Type) (h l : ℕ) : Set (Carrier M h) :=
  {x | match x with
    | .inl _ => True
    | .inr j => j.val < l}

theorem closed (l : ℕ) : ClosedThrough (h+1) (initial M h l) := by
  constructor
  · intro i _ x hx y hy
    have e := (parent_iff P.path P.cut _ _ _).mp hy
    cases y with
    | inl => exact trivial
    | inr j =>
      cases x with
      | inl => exact False.elim e
      | inr k =>
        change k.val < l at hx
        change j.val < l
        obtain ⟨a,b⟩ := e
        omega
  · intro i nz _ x hx a _ y t
    rintro _ ⟨j,rfl⟩
    rcases transfer_inv t with ⟨w,b,r,rfl,rfl,rfl,_⟩|⟨k,b,rfl,rfl,rfl,_⟩
    · exact trivial
    · exact hx
  · intro i _ t ht
    obtain ⟨_,rfl,_⟩ := (threshold_iff P.path P.cut _ _).mp ht
    exact trivial
  · intro i _ x _ y _ u hu
    obtain ⟨_,rfl,_⟩ := (similarity_iff P.path P.cut _ _ _ _).mp hu
    exact trivial
  · intro i _ x _ y _ u hu
    obtain ⟨_,_,_,_,_,rfl,_⟩ := wt_inv hu
    exact trivial

theorem closed_old : ClosedThrough (h+1) (Set.range (Sum.inl : M → Carrier M h)) := by
  have e : Set.range (Sum.inl : M → Carrier M h) = initial M h 0 := by
    ext x
    cases x <;> simp [initial]
  rw [e]
  exact closed 0

/-- Positive facts in a diagram are restricted to the unmarked stock. -/
def Supported (H : ℕ) (M : Type) [lang.Structure M] : Prop :=
  ∀ {k} (r : lang.Relations k) (a : Fin k → M), RelMap r a → ⟨k,r⟩ ∈ unmarkedSymbols H

private theorem extra_mem {r : lang.Relations k} {v : Fin k → Carrier M h}
    (e : extra h P.path P.cut k r v) : ⟨k,r⟩ ∈ unmarkedSymbols (h+1) := by
  rw [mem_unmarkedSymbols]
  match k with
  | 0 | _+4 => exact False.elim e
  | 1 =>
    have f (x : Carrier M h) (s : extra h P.path P.cut 1 r ![x]) :
        r.val.1 ≤ h+1 ∧ Unmarked r.val.1 r.val.2 := by
      cases x with
      | inl => exact False.elim s
      | inr j =>
        obtain ⟨a,b⟩ := s
        generalize r.val.1 - 1 = i at a b
        subst r
        cases i with
        | zero => exact ⟨Nat.succ_le_succ (Nat.zero_le _), by intro q; cases q⟩
        | succ i =>
          exact ⟨show i + 2 ≤ h + 1 by omega, by intro q; cases q⟩
    exact f (v 0) e
  | 2 =>
    have f (x y : Carrier M h) (s : extra h P.path P.cut 2 r ![x,y]) :
        r.val.1 ≤ h+1 ∧ Unmarked r.val.1 r.val.2 := by
      cases x <;> cases y <;> first
        | exact False.elim s
        | obtain ⟨a,b,_⟩ := s
          generalize r.val.1 - 2 = i at a b
          subst r
          exact ⟨show i + 2 ≤ h + 1 by omega, by intro q; cases q⟩
    exact f (v 0) (v 1) e
  | 3 =>
    have g (j : Fin (h+1)) (a : r = similaritySymbol (r.val.1 - 1))
        (b : j.val = r.val.1 - 1) : r.val.1 ≤ h+1 ∧ Unmarked r.val.1 r.val.2 := by
      generalize r.val.1 - 1 = i at a b
      subst r
      cases i with
      | zero => exact ⟨Nat.succ_le_succ (Nat.zero_le _), by intro q; cases q⟩
      | succ i => exact ⟨show i + 2 ≤ h + 1 by omega, by intro q; cases q⟩
    have f (x y u : Carrier M h) (s : extra h P.path P.cut 3 r ![x,y,u]) :
        r.val.1 ≤ h+1 ∧ Unmarked r.val.1 r.val.2 := by
      cases x <;> cases y <;> cases u <;> first
        | exact False.elim s
        | exact g _ s.1 s.2.1
    exact f (v 0) (v 1) (v 2) e

theorem supported (H : Supported (h+1) M) : Supported (h+1) (Carrier M h) := by
  intro k r a ha
  by_cases hk : 3 < k
  · rcases (big hk).mp ha with ⟨b,_,hb⟩|⟨m,nz,j,b,ej,er,_⟩
    · exact H _ _ hb
    · have t := (transferSymbol_mem_iff (h+1) m).mpr (by omega)
      rw [mem_unmarkedSymbols] at t ⊢
      change r.val.1 ≤ h+1 ∧ Unmarked r.val.1 r.val.2
      rw [er]
      exact t
  · change (if 3 < k then _ else _) at ha
    rw [ite_eq_right hk] at ha
    rcases ha with ⟨_,hb⟩|e
    · exact H _ _ hb
    · exact extra_mem e

/-- Read the path copy as a diagram with precisely the unmarked symbols. -/
noncomputable def diagram (P : Parameters M h) : Diagram (Carrier M h) where
  symbols := unmarkedSymbols (h+1)
  truth s a := (model P).RelMap s.val.2 a

theorem diagram_model (H : Supported (h+1) M) : (diagram P).model = model P := by
  ext
  case funMap n f xs => exact nomatch f
  case RelMap n r xs =>
    exact ⟨fun ⟨_,t⟩ => t, fun t => ⟨supported H r xs t,t⟩⟩

omit P in
/-- Explicit interface without a parameters instance. -/
theorem finiteLaws {z : ℕ → M} {d : M} (L : FiniteLaws (h+1) M MapBlockLaws)
    (p : Path h z) (hd : InOrder d) (floor : ∀ t, Threshold 0 t → ¬ Below d t) :
    letI := model (⟨z,d⟩ : Parameters M h)
    FiniteLaws (h+1) (Carrier M h) MapBlockLaws :=
  laws (P := ⟨z,d⟩) L p hd floor

omit P in
theorem diagram_laws {z : ℕ → M} {d : M} (H : Supported (h+1) M)
    (L : FiniteLaws (h+1) M MapBlockLaws) (p : Path h z) (hd : InOrder d)
    (floor : ∀ t, Threshold 0 t → ¬ Below d t) :
    letI := (diagram (⟨z,d⟩ : Parameters M h)).model
    FiniteLaws (h+1) (Carrier M h) MapBlockLaws := by
  rw [diagram_model (P := ⟨z,d⟩) H]
  exact finiteLaws L p hd floor

/-- Direct specialization to a given unmarked diagram. -/
theorem ofDiagram {α : Type} (D : Diagram α) (hs : D.symbols = unmarkedSymbols (h+1))
    {z : ℕ → α} {d : α} :
    letI := D.model
    FiniteLaws (h+1) α MapBlockLaws → Path h z → InOrder d →
      (∀ t, Threshold 0 t → ¬ Below d t) →
      letI := (diagram (⟨z,d⟩ : Parameters α h)).model
      FiniteLaws (h+1) (Carrier α h) MapBlockLaws := by
  let _ := D.model
  intro L p hd floor
  exact diagram_laws (fun _ _ t => Diagram.symbol_mem hs t) L p hd floor

/-- Restriction along the old inclusion recovers the original truth table,
including negative literals. -/
theorem diagram_restrict {α : Type} (D : Diagram α) (hs : D.symbols = unmarkedSymbols (h+1))
    (Q : Parameters α h) :
    letI := D.model
    (diagram Q).restrict Sum.inl = D := by
  rcases D with ⟨s,t⟩
  change s = _ at hs
  subst s
  let D : Diagram α := ⟨unmarkedSymbols (h+1),t⟩
  let _ := D.model
  change Diagram.mk (unmarkedSymbols (h+1))
    (fun s a => (model Q).RelMap s.val.2 (Sum.inl ∘ a)) = Diagram.mk _ t
  apply congrArg (Diagram.mk _)
  funext s a
  apply propext
  exact (old (P := Q) s.val.2 a).trans
    ⟨fun ⟨_,r⟩ => r, fun r => ⟨s.property,r⟩⟩

/-- The concrete extension of an unmarked diagram. The index h is the
last node index, so the mathematical height is h+1. -/
theorem copy_diagram {α : Type} (D : Diagram α) (hs : D.symbols = unmarkedSymbols (h+1))
    {z : ℕ → α} {d : α} :
    letI := D.model
    FiniteLaws (h+1) α MapBlockLaws → Path h z → InOrder d →
      (∀ t, Threshold 0 t → ¬ Below d t) →
      ∃ E : Diagram (Carrier α h), E.symbols = unmarkedSymbols (h+1) ∧
        E.restrict Sum.inl = D ∧
        letI := E.model
        FiniteLaws (h+1) (Carrier α h) MapBlockLaws ∧
        Path h (copy h : ℕ → Carrier α h) ∧
        (∀ i ≤ h, ∀ x u, Similarity i (copy h i : Carrier α h) (.inl x) (.inl u) ↔
          Cut i (z i) d x u) ∧
        (∀ (m : ℕ) [NeZero m] (j : Fin (h+1)) a y,
          transfer m (.inr j : Carrier α h) a y → y = fun _ => .inr j) ∧
        (∀ l, ClosedThrough (h+1) (initial α h l)) ∧
        ((∀ x : α, Retained (h+1) x) → ∀ x : Carrier α h, Retained (h+1) x) := by
  let _ := D.model
  intro L p hd floor
  let Q : Parameters α h := ⟨z,d⟩
  have H : Supported (h+1) α := fun _ _ t => Diagram.symbol_mem hs t
  refine ⟨diagram Q,rfl,diagram_restrict D hs Q,?_⟩
  rw [diagram_model (P := Q) H]
  exact ⟨laws (P := Q) L p hd floor, path (P := Q),
    fun _ hi => similarity (P := Q) hi, fun _ _ => undefined (P := Q),
    closed (P := Q), retained (P := Q)⟩

end VCSimpler.FO.Auxiliary.Clone.Finite
