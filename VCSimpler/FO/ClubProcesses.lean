module

public import VCSimpler.FO.ClubAgreement
public import VCSimpler.FO.HeightProcesses

/-! # The interval between two agreement limits

For countable presentations with infinite survivor systems, at the left endpoint there is at most one process of that internal
rank for each unused count. All other processes of that deletion
height have internal rank strictly between the two limits.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Ordinal Cardinal Auxiliary
open scoped ENat

variable {δ ε : Set.Iio (ω₁ : Ordinal.{0})}

/-- The rank constraints are imposed on the same presentation as the
height and the number of unused centers. -/
def betweenProcesses (δ ε : Ordinal.{0}) (u : ℕ∞) : Set Process :=
  {p | ∃ M : NatModel graphTheory, InfiniteSystemAt M.graph δ ∧ unusedCount M.graph = u ∧
    δ < graphInternalRank M.graph ∧ graphInternalRank M.graph < ε ∧ graphProcess M.graph = p}

theorem count_betweenProcesses (left : δ ∈ internalAgreementClub)
    (right : ε ∈ internalAgreementClub) (lt : δ < ε) (u : ℕ∞) :
    #(betweenProcesses δ.val ε.val u) = ℵ₀ := by
  apply le_antisymm
  · apply le_aleph0_iff_set_countable.mpr
    apply (countable_heightProcesses δ.property u).mono
    rintro p ⟨M,h,v,_,_,eq⟩
    exact ⟨M,h,v,eq⟩
  rw [← not_lt, lt_aleph0_iff_set_finite]
  intro finite
  let boundary : Set Process := {p | ∃ M : NatModel graphTheory, unusedCount M.graph = u ∧
    graphInternalRank M.graph = δ.val ∧ graphProcess M.graph = p}
  have single : boundary.Subsingleton := by
    rintro _ ⟨M,a,b,rfl⟩ _ ⟨N,c,d,rfl⟩
    exact (process_eq_at_internal_of_mem_club left M.satisfies N.satisfies b d).mpr
      (a.trans c.symm)
  have all : (heightProcesses δ.val u).Finite := by
    apply (single.finite.union finite).subset
    rintro p ⟨M,h,v,eq⟩
    have lower := (limit_le_processRank M left.1 h le_rfl).trans
      (processRank_le_internalRank M.graph)
    rcases lower.eq_or_lt with same | above
    · exact .inl ⟨M,v,same.symm,eq⟩
    refine .inr ⟨M,h,v,above,lt_of_not_ge ?_,eq⟩
    intro high
    obtain ⟨α,sys,le⟩ := (le_internalRank_iff_infiniteSystemAt_of_mem_club right M).mp high
    exact (show δ.val < ε.val from lt).not_ge (le.trans_eq (sys.graphHeight.unique h.graphHeight))
  exact (lt_aleph0_iff_set_finite.mpr all).ne (count_heightProcesses δ.property u)

end VCSimpler.FO.TriangleGraph.Wide
