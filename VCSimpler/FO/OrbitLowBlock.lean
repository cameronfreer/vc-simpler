module

public import VCSimpler.FO.EqualTerminalAmalgam

/-! # A finite block with a low entry and a full entry

Keep the parts and grades of the cardinality block. Change just the first
coordinate of the whole row to one. No proper part has size greater than
one, and all subsets are allowed reductions for these grades.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

open Finset UnsignedCode

/-- The whole row is `(1, n, ..., n)`. On proper masks the row is unchanged. -/
def lowBlock (n : ℕ) : Data (Fin n) where
  part := (cardinalBlock n).part
  grade B := B.card
  row B x := if x ∈ B then if B = univ ∧ x.val = 0 then 1 else B.card else 0
  empty := card_empty
  bound _ := le_rfl
  positive hx := by
    rw [ite_eq_left hx]
    split
    · exact Nat.one_pos
    · exact card_pos.mpr ⟨_, hx⟩
  le hx := by
    rw [ite_eq_left hx]
    split
    · exact card_pos.mpr ⟨_, hx⟩
    · exact le_rfl
  outside hx := ite_eq_right hx

namespace lowBlock

variable {n : ℕ}

theorem laws (n : ℕ) : Laws (lowBlock n) := by
  have h := cardinalBlock.laws n
  refine ⟨h.empty, h.whole, h.single, h.inter, h.mono, ?_, ?_, h.lifts⟩
  · intro B A part
    have nested (t : ℕ) : (lowBlock n).cuts B (t + 1) ∩ A ⊆ (lowBlock n).cuts B t ∩ A :=
      inter_subset_inter_right ((lowBlock n).cuts_nested B t)
    refine ⟨fun t ht => by rw [Data.cuts_low _ _ ht], nested, ?_,
      cardinalBlock.change (inter_subset_inter_right (filter_subset _ _)),
      fun t _ => cardinalBlock.change (nested t)⟩
    rcases part with small | rfl
    · right
      intro t ht
      rw [Data.cuts_low _ _ (ht.trans ((card_le_card inter_subset_right).trans small))]
    · left
      intro t _
      simp only [inter_univ]
  · intro B A _ eq x _
    rw [eq_of_subset_of_card_le inter_subset_left (show B.card ≤ (B ∩ A).card from eq.ge)]

private theorem proper {E : Finset (Fin n)} (h : (lowBlock n).part E) (lt : E.card < n) :
    E.card ≤ 1 := by
  rcases h with small | rfl
  · exact small
  · simp at lt

/-- Proper subblocks have size zero or one, so every smaller copy request
in the admissibility condition is empty. -/
theorem admissible (n : ℕ) : Admissible (lowBlock n) := by
  refine admissible_iff.mpr ⟨laws n, ?_, ?_⟩
  · intro m lt q e
    have small : m ≤ 1 := by simpa using proper e.image_part (by simpa using lt)
    have empty := (e.part ∅).mpr (by rw [map_empty]; exact (laws n).empty)
    have whole := (e.part univ).mpr e.image_part
    interval_cases m
    · exact (admissible_empty_iff q).mpr empty
    · exact (admissible_singleton_iff q).mpr ⟨empty, whole⟩
  · intro E part lt a _ A i _ d small D hd j _
    have zero : d = 0 := by have := proper part lt; omega
    subst d
    have em (B : Finset (Fin 0)) : B = ∅ := eq_empty_iff_forall_notMem.mpr fun x => x.elim0
    refine ⟨⟨Function.Embedding.ofIsEmpty, ?_, ?_, ?_, fun _ x => x.elim0⟩,
      fun x => (j x).elim0⟩
    · rw [em univ, map_empty]
      exact (laws n).empty
    · intro B
      rw [em B, map_empty]
      exact iff_of_true hd.laws.empty (laws n).empty
    · intro B
      rw [em B, map_empty, D.empty]
      exact (lowBlock n).empty

theorem grade (n : ℕ) : (lowBlock n).grade univ = n := by
  simp [lowBlock]

theorem low (two : 1 < n) : EqualTerminal.Low (lowBlock n) univ := by
  refine ⟨⟨0, by omega⟩, mem_univ _, ?_⟩
  rw [grade]
  simpa [lowBlock] using two

theorem full (two : 1 < n) : ∃ x, (lowBlock n).row univ x = n := by
  exact ⟨⟨1, two⟩, by simp [lowBlock]⟩

end lowBlock

/-- With no marked rounds all threshold sets are constant. -/
theorem labelled_none {n : ℕ} (D : Data (Fin n)) (J : Type) [LinearOrder J] :
    Labelled D (fun _ => (none : Mark J)) := by
  intro i C _
  let B := trace (start (fun _ : Fin n => none) i) C
  have full (t : ℕ) : cut B (fun _ => time i none) t = B :=
    filter_true_of_mem fun _ _ => le_top
  refine ⟨fun _ _ => full _, ?_, .inr (fun _ _ => full _), ?_, ?_⟩
  · intro t
    rw [full, full]
  · rw [full]
    exact Change.refl _
  · intro t _
    rw [full, full]
    exact Change.refl _

end VCSimpler.FO.Unsigned.System.LinearLabels
