module

public import VCSimpler.FO.AuxiliaryCutLiftConcreteMatch
public import VCSimpler.FO.AuxiliaryStableMatchDiagram

/-! # Assembling the map on a continued cut

The old cut fixes its top vertices. Each higher level contributes the
path node and an independently chosen vertex bijection. Sort disjointness
separates these contributions on both sides, while the partial order
correspondence agrees with the old match on order values.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.CutLift.Concrete.Core

open FirstOrder FirstOrder.Language Finset
open Survival Survival.StableMatch

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}

private theorem sameSort (A : Laws M) {s t : SortTag} {x : M}
    (a : InSort s x) (b : InSort t x) : s = t := by
  by_contra ne
  exact A.order.disjoint s t ne x a b

private theorem eitherSort (A : Laws M) (B : Laws N) {s t : SortTag} {x : M} {y : N}
    (a : InSort s x) (b : InSort s y) (h : InSort t x ∨ InSort t y) : s = t :=
  h.elim (sameSort A a) (sameSort B b)

/-- New nodes and vertices are outside the fragment of the old cut. -/
private theorem above (A : Laws M) {h j : ℕ} {x : M} (hj : h < j)
    (v : Node j x ∨ Vertex j x) : ¬ Retained (h+1) x := by
  rintro (o | ⟨l,hl,w⟩ | ⟨l,hl,w⟩) <;> rcases v with t | t
  all_goals
    first
    | have eq := sameSort A t o; simp at eq
    | have eq := sameSort A t w; simp at eq
  all_goals omega

variable [DecidableEq M] [DecidableEq N] [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {R : ℕ → (P : Set M) → (P → N) → Prop}
  {U : ℕ → Finset M} {V : ℕ → Finset N} {i : ℕ}

/-- The order information used in the continuation. Only the order
points appearing in the new finite domain have to be paired. -/
structure Pairs (C : Core A B c d hp hq R) where
  rel : M → N → Prop
  typed : ∀ ⦃x y⦄, rel x y → InOrder x ∧ InOrder y
  pair : ∀ ⦃x y z w⦄, rel x y → rel z w → (x = z ↔ y = w)
  point : ∀ i, rel (A.order.value i) (B.order.value i)
  old : ∀ a : C.dom, ∀ ⦃x y⦄, rel x y → (a.val = x ↔ C.map a = y)
  inj : Function.Injective C.map
  path : ∀ i, ∀ hi : i ≤ C.height, C.map ⟨p i,C.left.path i hi⟩ = q i

/-- The pointwise conditions needed on both sides of the correspondence. -/
private structure Pair {C : Core A B c d hp hq R} (E : Pairs C) (i : ℕ)
    (f : ∀ j, ↥(U j) ≃ ↥(V j)) (x : M) (y : N) : Prop where
  old : ∀ a : C.dom, x = a.val ↔ y = C.map a
  order : ∀ ⦃u v⦄, E.rel u v → (x = u ↔ y = v)
  high : x ∉ C.dom → ¬ InOrder x →
    ¬ Retained (C.height+1) x ∧ ¬ Retained (C.height+1) y
  node : ∀ j, C.height < j → Node j x ∨ Node j y → x = p j ∧ y = q j
  vertex : ∀ j, C.height ≤ j → j ≤ i → Vertex j x ∨ Vertex j y →
    ∃ z : U j, z.val = x ∧ (f j z).val = y

variable {C : Core A B c d hp hq R} (E : Pairs C) (f : ∀ j, ↥(U j) ≃ ↥(V j))

private theorem pair_old
    (ut : ∀ j, C.height ≤ j → j ≤ i → ∀ x ∈ U j, Vertex j x)
    (uh : U C.height = places C.r C.height) (vh : V C.height = places C.t C.height)
    (fh : ∀ a : C.dom, ∀ hx : a.val ∈ U C.height,
      C.map a = (f C.height ⟨a.val,hx⟩).val) (a : C.dom) :
    Pair E i f a.val (C.map a) := by
  have low := C.left.keep _ a.property
  have low' := C.right.keep _ (Set.mem_range_self a)
  refine ⟨fun b => Subtype.ext_iff.symm.trans E.inj.eq_iff.symm,
    E.old a,fun h => (h a.property).elim,?_,?_⟩
  · intro j hj h
    rcases h with n | n
    · exact (above A hj (.inl n) low).elim
    · exact (above B hj (.inl n) low').elim
  intro j hj ji v
  rcases hj.eq_or_lt with rfl | lt
  · rw [places_eq] at uh vh
    rcases v with vx | vy
    · have hx : a.val ∈ U C.height := by
        rw [uh]
        exact (C.left.vertices _ vx).mp a.property
      exact ⟨⟨a.val,hx⟩,rfl,(fh a hx).symm⟩
    · have hy : C.map a ∈ V C.height := by
        rw [vh]
        exact (C.right.vertices _ vy).mp (Set.mem_range_self a)
      obtain ⟨z,hz⟩ := (f C.height).surjective ⟨_,hy⟩
      have mem : z.val ∈ C.dom := (C.left.vertices _
        (ut _ le_rfl ji _ z.property)).mpr (uh ▸ z.property)
      have eq : (f C.height z).val = C.map a := congrArg Subtype.val hz
      have same : (⟨z.val,mem⟩ : C.dom) = a :=
        E.inj ((fh _ z.property).trans eq)
      exact ⟨z,congrArg Subtype.val same,eq⟩
  · rcases v with vx | vy
    · exact (above A lt (.inr vx) low).elim
    · exact (above B lt (.inr vy) low').elim

private theorem pair_order {x y} (h : E.rel x y) : Pair E i f x y := by
  have ⟨a,b⟩ := E.typed h
  refine ⟨fun z => eq_comm.trans ((E.old z h).trans eq_comm),
    fun _ _ r => E.pair h r,fun _ n => (n a).elim,?_,?_⟩
  · intro j _ n
    have eq := eitherSort A B a b n
    simp at eq
  · intro j _ _ v
    have eq := eitherSort A B a b v
    simp at eq

private theorem pair_new
    (ut : ∀ j, C.height ≤ j → j ≤ i → ∀ x ∈ U j, Vertex j x)
    (vt : ∀ j, C.height ≤ j → j ≤ i → ∀ x ∈ V j, Vertex j x)
    {j : ℕ} (hj : C.height < j) (ji : j ≤ i) {x : M} {y : N}
    (pair : (x = p j ∧ y = q j) ∨ ∃ z : U j, z.val = x ∧ (f j z).val = y) :
    Pair E i f x y := by
  have np := A.marks.typed j _ (hp.marked j)
  have nq := B.marks.typed j _ (hq.marked j)
  have sorts : (Node j x ∧ Node j y) ∨ (Vertex j x ∧ Vertex j y) := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨z,rfl,rfl⟩
    · exact .inl ⟨np,nq⟩
    · exact .inr ⟨ut j hj.le ji _ z.property,vt j hj.le ji _ (f j z).property⟩
  have l := above A hj (x := x) (sorts.imp And.left And.left)
  have r := above B hj (x := y) (sorts.imp And.right And.right)
  refine ⟨?_,?_,fun _ _ => ⟨l,r⟩,?_,?_⟩
  · intro a
    exact iff_of_false (fun eq => l (eq.symm ▸ C.left.keep _ a.property))
      (fun eq => r (eq.symm ▸ C.right.keep _ (Set.mem_range_self a)))
  · intro _ _ h
    exact iff_of_false (fun eq => l (.inl (eq.symm ▸ (E.typed h).1)))
      (fun eq => r (.inl (eq.symm ▸ (E.typed h).2)))
  · intro k _ h
    rcases pair with ⟨rfl,rfl⟩ | ⟨z,rfl,rfl⟩
    · obtain rfl := SortTag.nodes.inj (eitherSort A B np nq h)
      exact ⟨rfl,rfl⟩
    · have eq := eitherSort A B (ut j hj.le ji _ z.property)
        (vt j hj.le ji _ (f j z).property) h
      simp at eq
  · intro k _ _ h
    rcases pair with ⟨rfl,rfl⟩ | ⟨z,rfl,rfl⟩
    · have eq := eitherSort A B np nq h
      simp at eq
    · obtain rfl := SortTag.vertices.inj (eitherSort A B (ut j hj.le ji _ z.property)
        (vt j hj.le ji _ (f j z).property) h)
      exact ⟨z,rfl,rfl⟩

variable {E f} {x : M} {y : N}

/-- At the first step the parent is in the old cut. At each later
step it is the unique newly included node at its level. -/
private theorem Pair.parent (a : Pair E i f x y) (j : ℕ) (hj : C.height ≤ j) :
    y = q j ↔ x = p j := by
  rcases hj.eq_or_lt with rfl | lt
  · rw [← E.path _ le_rfl]
    exact (a.old _).symm
  · constructor
    · intro eq
      exact (a.node _ lt (.inr (eq.symm ▸ B.marks.typed _ _ (hq.marked j)))).1
    · intro eq
      exact (a.node _ lt (.inl (eq.symm ▸ A.marks.typed _ _ (hp.marked j)))).2

private theorem Pair.value (a : Pair E i f x y) (j : ℕ) :
    y = B.order.value j ↔ x = A.order.value j := by
  exact (a.order (E.point j)).symm

private theorem Pair.vertex_iff (a : Pair E i f x y)
    (ut : ∀ j, C.height ≤ j → j ≤ i → ∀ x ∈ U j, Vertex j x)
    (vt : ∀ j, C.height ≤ j → j ≤ i → ∀ x ∈ V j, Vertex j x)
    {j : ℕ} (hj : C.height ≤ j) (ji : j ≤ i) (z : U j) :
    x = z.val ↔ y = (f j z).val := by
  constructor
  · rintro rfl
    obtain ⟨w,eq,hw⟩ := a.vertex j hj ji (.inl (ut j hj ji _ z.property))
    rw [show w = z from Subtype.ext eq] at hw
    exact hw.symm
  · rintro rfl
    obtain ⟨w,hw,eq⟩ := a.vertex j hj ji (.inr (vt j hj ji _ (f j z).property))
    rw [(f j).injective (Subtype.ext eq)] at hw
    exact hw.symm

/-- Assemble the old match, the partial order correspondence, the path, and
the given levelwise vertex bijections. The map aligns every successive
pair of levels, including the first step out of the old cut. -/
theorem Pairs.map_exists (E : Pairs C) {D : Set M}
    (total : ∀ x ∈ D, InOrder x → ∃ y, E.rel x y) {i : ℕ} (hi : C.height < i)
    (U : ℕ → Finset M) (V : ℕ → Finset N) (f : ∀ j, ↥(U j) ≃ ↥(V j))
    (ut : ∀ j, C.height ≤ j → j ≤ i → ∀ x ∈ U j, Vertex j x)
    (vt : ∀ j, C.height ≤ j → j ≤ i → ∀ x ∈ V j, Vertex j x)
    (uh : U C.height = places C.r C.height) (vh : V C.height = places C.t C.height)
    (fh : ∀ a : C.dom, ∀ hx : a.val ∈ U C.height, C.map a = (f C.height ⟨a.val,hx⟩).val)
    (cover : ∀ x ∈ D, x ∈ C.dom ∨ InOrder x ∨
      ∃ j, C.height < j ∧ j ≤ i ∧ (x = p j ∨ x ∈ U j)) :
    ∃ m : D → N, Function.Injective m ∧
      (∀ x : D, ∀ h : x.val ∈ C.dom, m x = C.map ⟨x.val,h⟩) ∧
      (∀ x : D, InOrder x.val → E.rel x.val (m x)) ∧
      (∀ x : D, x.val ∉ C.dom → ¬ InOrder x.val →
        ¬ Retained (C.height+1) x.val ∧ ¬ Retained (C.height+1) (m x)) ∧
      (∀ j, C.height ≤ j → j < i →
        Aligned A B p q j (f j) (f (j+1)) (Subtype.val : D → M) m) ∧
      (∀ x : D, x.val = p i → m x = q i) ∧
      ∀ x : D, ∀ hx : x.val ∈ U i, m x = (f i ⟨x.val,hx⟩).val := by
  have ex (a : D) : ∃ y, Pair E i f a.val y := by
    rcases cover _ a.property with h | h | ⟨j,hj,ji,h|h⟩
    · exact ⟨_,pair_old E f ut uh vh fh ⟨_,h⟩⟩
    · obtain ⟨_,r⟩ := total _ a.property h
      exact ⟨_,pair_order E f r⟩
    · exact ⟨q j,pair_new E f ut vt hj ji (.inl ⟨h,rfl⟩)⟩
    · exact ⟨_,pair_new E f ut vt hj ji (.inr ⟨⟨_,h⟩,rfl,rfl⟩)⟩
  choose m hm using ex
  refine ⟨m,?_,fun a h => ((hm a).old ⟨_,h⟩).mp rfl,
    fun a h => by
      obtain ⟨_,r⟩ := total _ a.property h
      exact ((hm a).order r).mp rfl |>.symm ▸ r,fun a => (hm a).high,?_,
    fun a => ((hm a).parent i hi.le).mpr,
    fun a h => ((hm a).vertex_iff ut vt hi.le le_rfl ⟨_,h⟩).mp rfl⟩
  · intro a b eq
    apply Subtype.ext
    have other : Pair E i f b.val (m a) := eq.symm ▸ hm b
    rcases cover _ b.property with h | h | ⟨j,hj,ji,h|h⟩
    · exact ((hm a).old ⟨_,h⟩).mpr ((other.old ⟨_,h⟩).mp rfl)
    · obtain ⟨_,r⟩ := total _ b.property h
      exact ((hm a).order r).mpr ((other.order r).mp rfl)
    · exact (((hm a).parent j hj.le).mp ((other.parent j hj.le).mpr h)).trans h.symm
    · exact ((hm a).vertex_iff ut vt hj.le ji ⟨_,h⟩).mpr
        ((other.vertex_iff ut vt hj.le ji ⟨_,h⟩).mp rfl)
  · intro j hj ji
    exact ⟨fun a => (hm a).value,fun a => (hm a).parent j hj,
      fun a => (hm a).node _ (Nat.lt_succ_of_le hj),
      fun a => (hm a).vertex _ hj ji.le,
      fun a => (hm a).vertex _ (Nat.le_succ_of_le hj) ji⟩

end VCSimpler.FO.Auxiliary.CutLift.Concrete.Core


namespace VCSimpler.FO.Auxiliary.CutLift.Concrete.Cut

open FirstOrder FirstOrder.Language Finset Survival Survival.StableMatch
variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq M] [DecidableEq N] [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ThresholdIso A.order B.order}

theorem map_exists (C : Cut A B c d hp hq e) {D : Set M} {i : ℕ} (hi : C.height < i)
    (U : ℕ → Finset M) (V : ℕ → Finset N) (f : ∀ j, ↥(U j) ≃ ↥(V j))
    (ut : ∀ j, C.height ≤ j → j ≤ i → ∀ x ∈ U j, Vertex j x)
    (vt : ∀ j, C.height ≤ j → j ≤ i → ∀ x ∈ V j, Vertex j x)
    (uh : U C.height = places C.r C.height) (vh : V C.height = places C.t C.height)
    (fh : ∀ a : C.dom, ∀ hx : a.val ∈ U C.height, C.map a = (f C.height ⟨a.val,hx⟩).val)
    (cover : ∀ x ∈ D, x ∈ C.dom ∨ InOrder x ∨
      ∃ j, C.height < j ∧ j ≤ i ∧ (x = p j ∨ x ∈ U j)) :
    ∃ m : D → N, Function.Injective m ∧
      (∀ x : D, ∀ h : x.val ∈ C.dom, m x = C.map ⟨x.val,h⟩) ∧
      (∀ x : D, ∀ h : InOrder x.val, m x = (e.toEquiv ⟨x.val,h⟩).val) ∧
      (∀ x : D, x.val ∉ C.dom → ¬ InOrder x.val →
        ¬ Retained (C.height+1) x.val ∧ ¬ Retained (C.height+1) (m x)) ∧
      (∀ j, C.height ≤ j → j < i →
        Aligned A B p q j (f j) (f (j+1)) (Subtype.val : D → M) m) ∧
      (∀ x : D, x.val = p i → m x = q i) ∧
      ∀ x : D, ∀ hx : x.val ∈ U i, m x = (f i ⟨x.val,hx⟩).val := by
  let E : Core.Pairs C := {
    rel := fun x y => ∃ a : OrderPoint M, x = a.val ∧ y = (e.toEquiv a).val
    typed := by rintro _ _ ⟨a,rfl,rfl⟩; exact ⟨a.property,(e.toEquiv a).property⟩
    pair := by
      rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
      exact Subtype.ext_iff.symm.trans (e.toEquiv.injective.eq_iff.symm.trans Subtype.ext_iff)
    point := fun i => ⟨A.order.point i,rfl,by rw [e.map_point]; rfl⟩
    old := by rintro a _ _ ⟨b,rfl,rfl⟩; exact C.matched.order_eq a b
    inj := C.matched.matched.1
    path := C.path_eq }
  obtain ⟨m,inj,keep,ord,rest⟩ := E.map_exists (D := D)
    (fun x _ hx => ⟨_,⟨x,hx⟩,rfl,rfl⟩) hi U V f ut vt uh vh fh cover
  refine ⟨m,inj,keep,fun x h => ?_,rest⟩
  obtain ⟨a,eq,hit⟩ := ord x h
  exact hit.trans (congrArg (fun z => (e.toEquiv z).val) (Subtype.ext eq.symm))

end VCSimpler.FO.Auxiliary.CutLift.Concrete.Cut
