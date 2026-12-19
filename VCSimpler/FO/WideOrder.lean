module

public import VCSimpler.FO.AuxiliaryOrderIso
import Mathlib.Order.CountableDenseLinearOrder

/-! # Finite partial order maps over the named thresholds

The threshold pairs are always present. Only finitely many other pairs
are stored. Cofinality on the side of a request makes its realization a
finite interpolation problem in the other dense order.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder

variable {M N : Type} [lang.Structure M] [lang.Structure N]

/-- A partial order isomorphism over every threshold, finite off the constants. -/
structure WideOrder (o : OrderLaws M) (p : OrderLaws N) where
  rel : M → N → Prop
  typed : ∀ {x y}, rel x y → InOrder x ∧ InOrder y
  below_iff : ∀ {x y z w}, rel x y → rel z w → (Below y w ↔ Below x z)
  point : ∀ i, rel (o.value i) (p.value i)
  cover : ∃ S : Set (M × N), S.Finite ∧ ∀ x y, rel x y →
    (x,y) ∈ S ∨ ∃ i, x = o.value i ∧ y = p.value i

namespace WideOrder

variable {o : OrderLaws M} {p : OrderLaws N} {x z : M} {y w : N}

instance : Preorder (WideOrder o p) where
  le e d := ∀ ⦃x y⦄, e.rel x y → d.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ a b _ _ h := b (a h)

theorem mono {e d : WideOrder o p} (le : e ≤ d) (r : e.rel x y) : d.rel x y := le r

/-- The starting map with no extra pairs. -/
def constants (o : OrderLaws M) (p : OrderLaws N) : WideOrder o p where
  rel x y := ∃ i, x = o.value i ∧ y = p.value i
  typed := by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨o.value_mem i,p.value_mem i⟩
  below_iff := by
    rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
    exact (p.value_lt_iff _ _).trans (o.value_lt_iff _ _).symm
  point i := ⟨i,rfl,rfl⟩
  cover := ⟨∅,Set.finite_empty,fun _ _ h => .inr h⟩

variable (e : WideOrder o p)

def symm : WideOrder p o where
  rel y x := e.rel x y
  typed h := (e.typed h).symm
  below_iff a b := (e.below_iff a b).symm
  point := e.point
  cover := by
    obtain ⟨S,fin,all⟩ := e.cover
    refine ⟨Prod.swap '' S,fin.image _,?_⟩
    intro y x r
    rcases all x y r with h | ⟨i,a,b⟩
    · exact .inl ⟨_,h,rfl⟩
    · exact .inr ⟨i,b,a⟩

theorem single (a : e.rel x y) (b : e.rel x w) : y = w :=
  (p.linear _ _ (e.typed a).2 (e.typed b).2).resolve_right
    (fun h => o.irrefl x (by cases h with
      | inl u => exact (e.below_iff a b).mp u
      | inr u => exact (e.below_iff b a).mp u))

theorem pair (a : e.rel x y) (b : e.rel z w) : x = z ↔ y = w :=
  ⟨fun h => e.single (h ▸ a) b,fun h => e.symm.single (h ▸ a) b⟩

theorem threshold_iff (r : e.rel x y) (i : ℕ) : Threshold i y ↔ Threshold i x := by
  rw [p.threshold_iff,o.threshold_iff]
  exact (e.pair r (e.point i)).symm

theorem lt_point (r : e.rel x y) (i : ℕ) : Below y (p.value i) ↔ Below x (o.value i) :=
  e.below_iff r (e.point i)

theorem point_lt (r : e.rel x y) (i : ℕ) : Below (p.value i) y ↔ Below (o.value i) x :=
  e.below_iff (e.point i) r

/-- It suffices to interpolate against the finitely many extra pairs and
the initial segment of thresholds through one strictly above the request. -/
private theorem interpolate (co : o.Cofinal) (ox : InOrder x) :
    ∃ y : N, InOrder y ∧ ∀ a b, e.rel a b →
      (Below a x → Below b y) ∧ (Below x a → Below y b) := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, Below x (o.value k) := by
    by_contra! h
    exact o.cofinal_iff_no_upper_bound.mp co ⟨x,ox,h⟩
  obtain ⟨S,fin,all⟩ := e.cover
  let T := Prod.snd '' S ∪ p.value '' Set.Iic k
  have ft : T.Finite := (fin.image _).union ((Set.finite_Iic k).image _)
  have f : {b : OrderPoint N | b.val ∈ T}.Finite :=
    ft.preimage (Subtype.val_injective.injOn)
  let L := {b : OrderPoint N | b.val ∈ T ∧ ∃ a, e.rel a b.val ∧ Below a x}
  let U := {b : OrderPoint N | b.val ∈ T ∧ ∃ a, e.rel a b.val ∧ Below x a}
  have fl : L.Finite := f.subset fun _ h => h.1
  have fu : U.Finite := f.subset fun _ h => h.1
  let := p.asLinearOrder
  obtain ⟨dense,lo,hi,_⟩ := p.orderProperties
  let : Nonempty (OrderPoint N) := ⟨p.point 0⟩
  have lt (a) (ha : a ∈ fl.toFinset) (b) (hb : b ∈ fu.toFinset) : a < b := by
    obtain ⟨_,u,r,h⟩ := fl.mem_toFinset.mp ha
    obtain ⟨_,v,s,t⟩ := fu.mem_toFinset.mp hb
    exact (e.below_iff r s).mpr (o.trans _ _ _ h t)
  obtain ⟨y,l,u⟩ := Order.exists_between_finsets _ _ lt
  have top : Below y.val (p.value k) :=
    u (p.point k) (fu.mem_toFinset.mpr ⟨.inr ⟨k,Set.mem_Iic.mpr le_rfl,rfl⟩,_,e.point k,hk⟩)
  refine ⟨y.val,y.property,?_⟩
  intro a b r
  by_cases h : b ∈ T
  · let z : OrderPoint N := ⟨b,(e.typed r).2⟩
    exact ⟨fun v => l z (fl.mem_toFinset.mpr ⟨h,a,r,v⟩),
      fun v => u z (fu.mem_toFinset.mpr ⟨h,a,r,v⟩)⟩
  obtain ⟨i,rfl,rfl⟩ := (all a b r).resolve_left (fun t => h (.inl ⟨_,t,rfl⟩))
  have big : k < i := lt_of_not_ge fun v => h (.inr ⟨i,v,rfl⟩)
  exact ⟨fun v => (o.irrefl _ (o.trans _ _ _ (o.trans _ _ _ hk (o.value_lt big)) v)).elim,
    fun _ => p.trans _ _ _ top (p.value_lt big)⟩

theorem forth (co : o.Cofinal) (ox : InOrder x) :
    ∃ d : WideOrder o p, e ≤ d ∧ ∃ y, d.rel x y := by
  by_cases mem : ∃ y, e.rel x y
  · exact ⟨e,le_rfl,mem⟩
  obtain ⟨y,oy,hit⟩ := e.interpolate co ox
  have cmp (a b) (r : e.rel a b) :
      (Below b y ↔ Below a x) ∧ (Below y b ↔ Below x a) := by
    obtain ⟨l,u⟩ := hit a b r
    have ne : a ≠ x := fun eq => mem ⟨b,eq ▸ r⟩
    rcases (o.linear _ _ (e.typed r).1 ox).resolve_left ne with h | h
    · exact ⟨iff_of_true (l h) h,iff_of_false
        (fun t => p.irrefl _ (p.trans _ _ _ (l h) t))
        (fun t => o.irrefl _ (o.trans _ _ _ h t))⟩
    · exact ⟨iff_of_false (fun t => p.irrefl _ (p.trans _ _ _ t (u h)))
        (fun t => o.irrefl _ (o.trans _ _ _ t h)),iff_of_true (u h) h⟩
  refine ⟨{ rel := fun a b => e.rel a b ∨ a = x ∧ b = y
            typed := ?_
            below_iff := ?_
            point := fun i => .inl (e.point i)
            cover := ?_ },fun _ _ h => .inl h,y,.inr ⟨rfl,rfl⟩⟩
  · rintro _ _ (r | ⟨rfl,rfl⟩)
    · exact e.typed r
    · exact ⟨ox,oy⟩
  · rintro _ _ _ _ (r | ⟨rfl,rfl⟩) (s | ⟨rfl,rfl⟩)
    · exact e.below_iff r s
    · exact (cmp _ _ r).1
    · exact (cmp _ _ s).2
    · exact iff_of_false (p.irrefl _) (o.irrefl _)
  · obtain ⟨S,fin,all⟩ := e.cover
    refine ⟨insert (x,y) S,fin.insert _,?_⟩
    rintro a b (r | ⟨rfl,rfl⟩)
    · exact (all _ _ r).imp_left (fun h => .inr h)
    · exact .inl (.inl rfl)

theorem back (co : p.Cofinal) (oy : InOrder y) :
    ∃ d : WideOrder o p, e ≤ d ∧ ∃ x, d.rel x y := by
  obtain ⟨d,le,hit⟩ := e.symm.forth co oy
  exact ⟨d.symm,fun _ _ r => le r,hit⟩

/-- Prescribe every order point of a finite request, ignoring other sorts. -/
theorem forth_set (co : o.Cofinal) {S : Set M} (fin : S.Finite) :
    ∃ d : WideOrder o p, e ≤ d ∧ ∀ x ∈ S, InOrder x → ∃ y, d.rel x y := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨e,le_rfl,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨d,le,hit⟩ := ih
    by_cases h : InOrder a
    · obtain ⟨g,inc,y,hy⟩ := d.forth co h
      refine ⟨g,le.trans inc,?_⟩
      rintro _ (rfl | hx) ox
      · exact ⟨_,hy⟩
      · obtain ⟨_,r⟩ := hit _ hx ox
        exact ⟨_,inc r⟩
    · refine ⟨d,le,?_⟩
      rintro _ (rfl | hx) ox
      · exact (h ox).elim
      · exact hit _ hx ox

theorem back_set (co : p.Cofinal) {T : Set N} (fin : T.Finite) :
    ∃ d : WideOrder o p, e ≤ d ∧ ∀ y ∈ T, InOrder y → ∃ x, d.rel x y := by
  obtain ⟨d,le,hit⟩ := e.symm.forth_set co fin
  exact ⟨d.symm,fun _ _ r => le r,hit⟩

theorem tuples (c : o.Cofinal) (d : p.Cofinal) {ι κ : Type} [Finite ι] [Finite κ]
    (a : ι → OrderPoint M) (b : κ → OrderPoint N) :
    ∃ g : WideOrder o p, e ≤ g ∧
      (∃ u : ι → OrderPoint N, ∀ i, g.rel (a i).val (u i).val) ∧
      (∃ v : κ → OrderPoint M, ∀ j, g.rel (v j).val (b j).val) := by
  obtain ⟨f,ef,left⟩ := e.forth_set c (Set.finite_range (Subtype.val ∘ a))
  obtain ⟨g,fg,right⟩ := f.back_set d (Set.finite_range (Subtype.val ∘ b))
  choose u hu using fun i => left _ (Set.mem_range_self i) (a i).property
  choose v hv using fun j => right _ (Set.mem_range_self j) (b j).property
  exact ⟨g,ef.trans fg,⟨fun i => ⟨_,(f.typed (hu i)).2⟩,fun i => fg (hu i)⟩,
    ⟨fun j => ⟨_,(g.typed (hv j)).1⟩,hv⟩⟩

end WideOrder

end VCSimpler.FO.Auxiliary
