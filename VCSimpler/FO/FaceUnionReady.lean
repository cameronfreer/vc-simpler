module

public import VCSimpler.FO.FaceTransportRoots

/-! # Readiness of a union from the diagrams supplying its cells -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset SupportGrade

variable {X : Type} [DecidableEq X] {U : Diagram ℕ X}

private theorem retained_empty_of_part (empty : U.data.part ∅) : U.Retained ∅ := by
  refine ⟨U.ideal_empty, by rw [U.carrier_empty]; exact empty, ?_⟩
  intro E _ sub
  rw [U.carrier_empty] at sub
  refine .inr ⟨∅, U.ideal_empty, Subset.refl _, U.carrier_empty.trans (subset_empty.mp sub).symm, ?_⟩
  intro A _ ae
  exact .inr ⟨∅, U.ideal_empty, Subset.refl _,
    U.carrier_empty.trans (subset_empty.mp (ae.trans sub)).symm⟩

/-- Each occupied cell can come from a different ready diagram. Agreement on the
source ideal suffices for the presentation of the cell and all tests on its root. -/
theorem ready_of_local_sources (closed : InterClosed U.data.part) (empty : U.data.part ∅)
    (presented : Union.Presented U.data ∅)
    (sources : ∀ j : ℕ, (U.cell j = ∅ ∧ U.pred j = ∅) ∨
      ∃ (T : Diagram ℕ X) (I : Finset ℕ) (e : ℕ ↪ ℕ),
        T.Ready ∧ FaceTransport.Maps T U I e (Function.Embedding.refl X) ∧
        j ∈ I.map e ∧ Union.SameOn T.data U.data (T.carrier I)) :
    U.Ready := by
  have localCell (j : ℕ) :
      Union.Presented U.data (U.cell j) ∧ U.data.part (U.root j) ∧
      ((∃ i ∈ U.pred j, U.root j ⊆ U.cell i) ∨
        ∃ Q, U.Retained Q ∧ Q ⊆ U.pred j ∧ U.carrier Q = U.root j ∧ U.Matches Q) := by
    rcases sources j with ⟨cell, _⟩ | ⟨T, I, e, ready, h, mem, same⟩
    · have root : U.root j = ∅ := by rw [Diagram.root, cell, empty_inter]
      rw [root, cell]
      exact ⟨presented, empty, .inr ⟨∅, retained_empty_of_part empty, empty_subset _,
        U.carrier_empty, U.matches_empty⟩⟩
    obtain ⟨i, hi, rfl⟩ := mem_map.mp mem
    have sub := T.cell_sub hi
    have agree : Union.SameOn T.data U.data (T.cell i) :=
      ⟨fun B b => same.part B (b.trans sub), fun B b => same.grade B (b.trans sub),
        fun B b => same.row B (b.trans sub)⟩
    rw [← h.cell i hi, ← h.root hi, ← h.pred i hi, map_refl, map_refl]
    refine ⟨agree.presented (ready.pieces i),
      (agree.part _ (T.root_sub_cell i)).mp (ready.roots i), ?_⟩
    rcases ready.source i with ⟨a, ha, inside⟩ | ⟨Q, retained, pre, eq, matchQ⟩
    · refine .inl ⟨e a, (mem_map' e).mpr ha, ?_⟩
      rw [← h.cell a (h.ideal hi ha), map_refl]
      exact inside
    have qi := pre.trans (h.ideal hi)
    have g := h.sub retained.ideal qi
    have small := T.carrier_mono qi
    refine .inr ⟨Q.map e, g.retained retained ?_, map_subset_map.mpr pre, ?_, g.matches ?_⟩
    · intro B b
      rw [map_refl]
      exact same.part B (b.trans small)
    · rw [← h.carrier qi, map_refl, eq]
    · intro B b
      rw [map_refl]
      exact (matchQ b).trans (same.grade B (b.trans small))
  exact ⟨closed, fun j => (localCell j).1, fun j => (localCell j).2.1,
    fun j => (localCell j).2.2⟩

end VCSimpler.FO.Unsigned.FaceBoundary
