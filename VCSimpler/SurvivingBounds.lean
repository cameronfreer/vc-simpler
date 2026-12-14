module

public import VCSimpler.ReturnMaps

/-! # Tests for a surviving bound

We only isolate the required list in the union. At each individual stage
it is enough to see the finite positive evidence and no forbidden entry.
-/

@[expose] public section

namespace VCSimpler.Returns

open Set

variable {L A Y : Type*}

theorem union_guard (J : ℕ → Set L) (inc : ∀ i j, i ≤ j → J i ⊆ J j)
    {F q : Set L} (fin : F.Finite) (sub : F ⊆ q)
    (isolate : F ⊆ ⋃ i, J i → (⋃ i, J i) ⊆ q → (⋃ i, J i) = q) :
    (⋃ i, J i) = q ↔ ∃ k, ∀ i ≥ k, F ⊆ J i ∧ J i ⊆ q := by
  constructor
  · intro eq
    have cap : F ⊆ ⋃ i, J i := eq.symm ▸ sub
    have bound : ∃ k, F ⊆ J k := by
      clear sub isolate
      induction F, fin using Set.Finite.induction_on with
      | empty => exact ⟨0,empty_subset _⟩
      | @insert x S _ _ ih =>
        obtain ⟨m,hm⟩ := mem_iUnion.mp (cap (mem_insert x S))
        obtain ⟨n,hn⟩ := ih ((subset_insert x S).trans cap)
        exact ⟨max m n,insert_subset (inc _ _ (le_max_left m n) hm)
          (hn.trans (inc _ _ (le_max_right m n)))⟩
    obtain ⟨k,h⟩ := bound
    refine ⟨k,fun i le => ⟨h.trans (inc _ _ le),?_⟩⟩
    exact (subset_iUnion J i).trans eq.subset
  · rintro ⟨k,h⟩
    apply isolate ((h k le_rfl).1.trans (subset_iUnion J k))
    exact iUnion_subset fun i =>
      (inc i (max i k) (le_max_left ..)).trans (h _ (le_max_right ..)).2

variable (R : A → A → (Y → Y) → Prop) (C : A → Y → Prop)

/-- At one of the states, a finite menu covers all moves inside D. -/
def Menus : Prop :=
  ∀ D : Set A, D.Nonempty → ∃ a ∈ D, ∃ F : Set Y, F.Finite ∧
    ∀ b ∈ D, ∀ f, R a b f → ∃ y ∈ F, C a y ∧ C b (f y)

/-- One can trade a finite menu for a single name, possibly changing
the starting state. The only permanence needed here is no reentry. -/
theorem menus_iff [Nonempty Y] (comp : Composes R)
    (interval : ∀ {a b c f g}, R a b f → R b c g →
      ∀ y, C a y → C c (g (f y)) → C b (f y)) :
    Menus R C ↔ Elimination R C := by
  constructor
  · intro menus D ne
    obtain ⟨a,ha,F,fin,h⟩ := menus D ne
    suffices aux : ∀ z ∈ D, ∀ t : Y → Y,
        (∀ b ∈ D, ∀ f, R z b f → ∃ y ∈ F, C z (t y) ∧ C b (f (t y))) →
        ∃ u ∈ D, ∃ y, ∀ b ∈ D, ∀ f, R u b f → C u y ∧ C b (f y) from aux a ha id h
    clear h a ha
    induction F, fin using Set.Finite.induction_on with
    | empty =>
      intro a ha t h
      exact ⟨a,ha,Classical.ofNonempty,fun b hb f step =>
        (h b hb f step).elim fun _ t => (notMem_empty _ t.1).elim⟩
    | @insert x S _ _ ih =>
      intro a ha t h
      by_cases good : ∀ b ∈ D, ∀ f, R a b f → C a (t x) ∧ C b (f (t x))
      · exact ⟨a,ha,t x,good⟩
      obtain ⟨b,bad⟩ := not_forall.mp good
      obtain ⟨hb,bad⟩ := not_imp.mp bad
      obtain ⟨f,bad⟩ := not_forall.mp bad
      obtain ⟨e,loss⟩ := not_imp.mp bad
      apply ih b hb (f ∘ t)
      intro c hc g eg
      obtain ⟨y,hy,p,q⟩ := h c hc _ (comp e eg)
      rcases mem_insert_iff.mp hy with rfl | hi
      · exact (loss ⟨p,interval e eg _ p q⟩).elim
      exact ⟨y,hi,interval e eg _ p q,q⟩
  · intro h D ne
    obtain ⟨a,ha,y,p⟩ := h D ne
    exact ⟨a,ha,{y},finite_singleton _,fun b hb f e => ⟨y,mem_singleton _,p b hb f e⟩⟩

/-- All returns and even all stationary words can work while a moving
path fails. The name y expires as soon as the position passes y. -/
theorem drift :
    let R := fun (a b : ℕ) (f : ℕ → ℕ) => a ≤ b ∧ f = id
    let C := fun (a y : ℕ) => a ≤ y
    Composes R ∧ (∀ a, ∃ y, C a y ∧ ∀ f, R a a f → C a (f y)) ∧ ¬AllPaths R C := by
  dsimp only
  refine ⟨?_,fun a => ⟨a,le_rfl,fun f e => by rw [e.2]; exact le_rfl⟩,?_⟩
  · rintro a b c f g ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u.trans v,rfl⟩
  · intro h
    obtain ⟨a,_,y,save⟩ := eliminate _ _ id Function.surjective_id h univ univ_nonempty
    exact (Nat.not_succ_le_self y)
      ((le_max_right a (y+1)).trans (save _ (mem_univ _) id ⟨le_max_left ..,rfl⟩).2)

end VCSimpler.Returns
