module

public import VCSimpler.FO.Unsigned
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-! # Lifting unsigned schedules through a prescribed cap -/

@[expose] public section

namespace VCSimpler.FO.Unsigned

open Finset

variable {X : Type*} [DecidableEq X] {P : Finset X → Prop} {g : Finset X → ℕ}
  {A B : Finset X} {row : Finset X → ℕ → Finset X} {r c s : ℕ → Finset X}

/-- The prescribed cap only specifies thresholds through the ambient grade. -/
def Permitted (g : Finset X → ℕ) (row : Finset X → ℕ → Finset X)
    (B : Finset X) (c : ℕ → Finset X) : Prop :=
  (∀ t, t ≤ g B → c t = row B t) ∨ (∀ t, t ≤ g B → c t = B)

/-- The trace is exact at all times. Beyond the cap the lift has the trace's
grade and can lose points only when its trace does. -/
structure ScheduleLift (P : Finset X → Prop) (g : Finset X → ℕ)
    (row : Finset X → ℕ → Finset X) (B A : Finset X) (r s : ℕ → Finset X) : Prop where
  legal : Legal P g row B s
  trace : ∀ t, s t ∩ A = r t
  grade : ∀ t, g B < t → g (s t) = g (r t)
  repeat_of_trace : ∀ t, g B < t → r (t + 1) = r t → s (t + 1) = s t

omit [DecidableEq X] in
private theorem chain {D : ℕ → Finset X → Prop} {T : ℕ → Finset X → Finset X → Prop}
    (init : ∃ W, D 0 W)
    (step : ∀ t W, D t W → ∃ V, D (t + 1) V ∧ T t W V) :
    ∃ s : ℕ → Finset X, (∀ t, D t (s t)) ∧ ∀ t, T t (s t) (s (t + 1)) := by
  obtain ⟨W, hw⟩ := init
  let next (t : ℕ) (w : {W // D t W}) : {V // D (t + 1) V} :=
    ⟨(step t w.val w.property).choose, (step t w.val w.property).choose_spec.1⟩
  let u : ∀ t, {W // D t W} := Nat.rec (motive := fun t => {W // D t W}) ⟨W, hw⟩ next
  exact ⟨fun t => (u t).val, fun t => (u t).property,
    fun t => (step t (u t).val (u t).property).choose_spec.2⟩

theorem Legal.subset (h : Legal P g row B s) {m n : ℕ} (le : m ≤ n) : s n ⊆ s m := by
  induction le with
  | refl => exact Subset.refl _
  | step _ ih => exact (h.nested _).trans ih

/-- Clause (i) is needed here only for grade monotonicity and legality of the
whole row. Clause (ii) is used on submasks of B at the fixed part A. -/
theorem Legal.lift (root : Legal P g row (B ∩ A) r)
    (le : g (B ∩ A) ≤ g B) (zero : g B = 0 → B = ∅)
    (whole : Legal P g row B (row B))
    (lifts : ∀ W, W ⊆ B → Lifts P g W A)
    (cap : Permitted g row B c) (compat : ∀ t, t ≤ g B → c t ∩ A = r t) :
    ∃ s, ScheduleLift P g row B A r s ∧ ∀ t, t ≤ g B → s t = c t := by
  have pos : ∀ t, t ≤ 1 → t ≤ g B → c t = B := by
    intro t ht hk
    rcases cap with a | a
    · exact (a t hk).trans (whole.positive t ht)
    · exact a t hk
  let D (t : ℕ) (W : Finset X) := W ⊆ B ∧ W ∩ A = r t ∧
    (t ≤ g B → W = c t) ∧ (g B < t → g W = g (r t))
  let T (t : ℕ) (W V : Finset X) := V ⊆ W ∧ (g B ≤ t → Change P g W V) ∧
    (g B < t → r (t + 1) = r t → V = W)
  have init : ∃ W, D 0 W := by
    refine ⟨c 0, ?_, compat 0 (Nat.zero_le _), fun _ => rfl, by omega⟩
    rw [pos 0 (by decide) (Nat.zero_le _)]
  have step : ∀ t W, D t W → ∃ V, D (t + 1) V ∧ T t W V := by
    rintro t W ⟨wb, wa, wc, wg⟩
    by_cases low : t + 1 ≤ g B
    · have sub : c (t + 1) ⊆ W := by
        rw [wc (by omega)]
        rcases cap with a | a
        · rw [a _ low, a t (by omega)]
          exact whole.nested t
        · rw [a _ low, a t (by omega)]
      exact ⟨c (t + 1), ⟨sub.trans wb, compat _ low, fun _ => rfl, by omega⟩,
        sub, by omega, by omega⟩
    by_cases same : g B < t ∧ r (t + 1) = r t
    · exact ⟨W, ⟨wb, wa.trans same.2.symm, by omega, fun _ => by rw [same.2, wg same.1]⟩,
        Subset.refl _, fun _ => Change.refl _, fun _ _ => rfl⟩
    have move : Change P g (W ∩ A) (r (t + 1)) := by
      rw [wa]
      exact root.step t (by omega)
    obtain ⟨V, hv, va, vg⟩ := lifts W wb move
    exact ⟨V, ⟨hv.1.trans wb, va, by omega, fun _ => vg⟩, hv.1, fun _ => hv,
      fun ht eq => (same ⟨ht, eq⟩).elim⟩
  obtain ⟨s, hs, st⟩ := chain init step
  have sc : ∀ t, t ≤ g B → s t = c t := fun t => (hs t).2.2.1
  refine ⟨s, ⟨?_, fun t => (hs t).2.1, fun t => (hs t).2.2.2, fun t => (st t).2.2⟩, sc⟩
  refine ⟨?_, fun t => (st t).1, ?_, ?_, fun t => (st t).2.1⟩
  · intro t ht
    by_cases hk : t ≤ g B
    · exact (sc t hk).trans (pos t ht hk)
    · exact Finset.Subset.antisymm (hs t).1 (by rw [zero (by omega)]; exact empty_subset _)
  · rcases cap with a | a
    · exact Or.inl fun t ht => (sc t ht).trans (a t ht)
    · exact Or.inr fun t ht => (sc t ht).trans (a t ht)
  · rw [sc _ le_rfl]
    rcases cap with a | a
    · rw [a _ le_rfl]
      exact whole.start
    · rw [a _ le_rfl]
      exact Change.refl _

/-- When grades agree, clause (i)'s row agreement gives the required cap. -/
theorem Legal.lift_of_grade_eq (root : Legal P g row (B ∩ A) r)
    (eq : g (B ∩ A) = g B) (zero : g B = 0 → B = ∅)
    (whole : Legal P g row B (row B))
    (lifts : ∀ W, W ⊆ B → Lifts P g W A)
    (agree : ∀ t, t ≤ g B → row B t ∩ A = row (B ∩ A) t) :
    ∃ s, ScheduleLift P g row B A r s := by
  have compatible : ∃ c, Permitted g row B c ∧ ∀ t, t ≤ g B → c t ∩ A = r t := by
    rcases root.cap with a | a
    · exact ⟨row B, Or.inl (fun _ _ => rfl),
        fun t ht => (agree t ht).trans (a t (eq.symm ▸ ht)).symm⟩
    · exact ⟨fun _ => B, Or.inr (fun _ _ => rfl), fun t ht => (a t (eq.symm ▸ ht)).symm⟩
  obtain ⟨c, cap, compat⟩ := compatible
  obtain ⟨s, hs, _⟩ := root.lift eq.le zero whole lifts cap compat
  exact ⟨s, hs⟩

/-- A threshold of minimum size beyond the cap realizes both survivor sets. -/
theorem ScheduleLift.survivors (h : ScheduleLift P g row B A r s) :
    ∃ W : Finset X, (∀ x, x ∈ W ↔ ∀ t, x ∈ s t) ∧
      (∀ x, x ∈ W ∩ A ↔ ∀ t, x ∈ r t) ∧ g W = g (W ∩ A) := by
  classical
  have existsSize : ∃ n, ∃ t, g B < t ∧ (s t).card = n :=
    ⟨_, g B + 1, Nat.lt_succ_self _, rfl⟩
  obtain ⟨t, ht, size⟩ := Nat.find_spec existsSize
  have sub (u : ℕ) : s t ⊆ s u := by
    rcases le_total u t with le | le
    · exact h.legal.subset le
    have minSize : (s t).card ≤ (s u).card := by
      rw [size]
      exact Nat.find_min' existsSize ⟨u, ht.trans_le le, rfl⟩
    exact (eq_of_subset_of_card_le (h.legal.subset le) minSize).symm.subset
  refine ⟨s t, fun x => ⟨fun hx u => sub u hx, fun hx => hx t⟩, ?_, ?_⟩
  · intro x
    constructor
    · intro hx u
      rw [← h.trace u]
      exact inter_subset_inter_right (sub u) hx
    · intro hx
      rw [h.trace t]
      exact hx t
  · rw [h.trace t]
    exact h.grade t ht

end VCSimpler.FO.Unsigned
