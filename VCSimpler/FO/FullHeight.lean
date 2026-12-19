module

public import VCSimpler.FO.UnsignedGeneric

/-! # Height from cardinality blocks at every round

Arbitrarily large cardinality blocks at each round give unbounded grades
there. For a well-order, only unmarked points remain at the end of the
schedule. A finite grade on this remainder makes the process stop.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

open Finset
open scoped Classical

variable {X J : Type} [DecidableEq X] [LinearOrder J]

/-- A common time of `n + 1` exceeds the size of every trace of an `n`-point block. -/
theorem cardinalBlock.time_succ (i : J) (n : ℕ) :
    Labelled (cardinalBlock n) (fun _ => some (i, ⟨n + 1, Nat.succ_pos n⟩)) := by
  apply cardinalBlock.labelled
  intro j x d eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact (card_le_univ _).trans (by simp)

/-- The blocks witness unbounded grades and a departure at every accessible round. -/
theorem schedule_of_filled (s : System X) (l : X → Mark J)
    (h : ∀ i, s.Lawful (start l i) (time i ∘ l))
    (filled : ∀ (i : J) (n : ℕ), ∃ f : Fin n ↪ X,
      Realizes s l (cardinalBlock n) (fun _ => some (i, ⟨n + 1, Nat.succ_pos n⟩)) f) :
    Schedule s (erase ∘ l) (w J) := by
  constructor
  · intro β lt
    obtain ⟨i, rfl⟩ := rank_surj lt
    simp only [live_rank, Function.comp_apply, erase_time]
    exact h i.val
  · intro β lt
    obtain ⟨i, rfl⟩ := rank_surj lt
    rw [live_rank, s.K_eq_top_iff]
    intro m
    obtain ⟨f, hf⟩ := filled i.val (m + 1)
    have tr : trace (start l i.val) (univ.map f) = univ.map f := by
      apply filter_eq_self.mpr
      intro y hy
      obtain ⟨a, _, rfl⟩ := mem_map.mp hy
      change present i.val (l (f a))
      simp [hf.label, present]
    refine ⟨⟨univ.map f, hf.closed⟩, ?_⟩
    change m < s.data.grade (trace (start l i.val) (univ.map f))
    rw [tr, hf.grade]
    simp [cardinalBlock]
  · intro β lt
    obtain ⟨i, rfl⟩ := rank_surj lt
    obtain ⟨f, hf⟩ := filled i.val 1
    exact ⟨f 0, ⟨1 + 1, Nat.succ_pos 1⟩, by simp [hf.label, erase, i.property]⟩

private theorem isHeight_of_inactive [WellFoundedLT J] {s : System X} {l : X → Mark J}
    (schedule : Schedule s (erase ∘ l) (w J)) (stop : ¬ s.Active {x | l x = none}) :
    s.IsHeight (w J) ∧ s.remaining (w J) = {x | l x = none} ∧
      ∀ x, s.label x = erase (l x) := by
  have last : live (erase ∘ l) (w J) = {x | l x = none} := by
    rw [live_end]
    ext x
    change survives (l x) ↔ l x = none
    rcases l x with _ | ⟨j, d⟩
    · simp [survives]
    · have accessible : j ∈ OrderMarkers.wfPart J := wellFounded_lt.apply j
      simp [survives, accessible]
  rw [← last] at stop
  exact ⟨schedule.isHeight stop, (schedule.remaining_eq le_rfl).trans last,
    fun x => (schedule.label_eq stop x).trans (erase_project _)⟩

/-- In a well-order, legal marks and arbitrarily large blocks at each round
determine the height and all labels, and leave no points at the end. -/
theorem isHeight_of_filled [WellFoundedLT J] (s : System X) (l : X → Mark J)
    (full : ∀ x, l x ≠ none)
    (h : ∀ i, s.Lawful (start l i) (time i ∘ l))
    (filled : ∀ (i : J) (n : ℕ), ∃ f : Fin n ↪ X,
      Realizes s l (cardinalBlock n) (fun _ => some (i, ⟨n + 1, Nat.succ_pos n⟩)) f) :
    s.IsHeight (w J) ∧ s.remaining (w J) = ∅ ∧ ∀ x, s.label x = erase (l x) := by
  obtain ⟨height, remaining, labels⟩ := isHeight_of_inactive (schedule_of_filled s l h filled)
    (fun ⟨_, x, hx, _⟩ => full x hx)
  exact ⟨height, remaining.trans (Set.eq_empty_of_forall_notMem full), labels⟩

/-- A finite grade on the unmarked points stops the process exactly at the
end of the well-order and leaves those points as the remainder. -/
theorem isHeight_of_finite_grade [WellFoundedLT J] (s : System X) (l : X → Mark J)
    (h : ∀ i, s.Lawful (start l i) (time i ∘ l))
    (filled : ∀ (i : J) (n : ℕ), ∃ f : Fin n ↪ X,
      Realizes s l (cardinalBlock n) (fun _ => some (i, ⟨n + 1, Nat.succ_pos n⟩)) f)
    (finite : s.K {x | l x = none} ≠ ⊤) :
    s.IsHeight (w J) ∧ s.remaining (w J) = {x | l x = none} ∧
      ∀ x, s.label x = erase (l x) :=
  isHeight_of_inactive (schedule_of_filled s l h filled) (fun active => finite active.1)

end VCSimpler.FO.Unsigned.System.LinearLabels
