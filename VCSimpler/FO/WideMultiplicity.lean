module

public import VCSimpler.FO.WideMultiplicityBounds
public import VCSimpler.FO.WideCount
public import VCSimpler.FO.InternalProcessCount

/-! # Countable multiplicities at all graph ranks

A positive height α contributes only the process ranks ω + 1 + α
and its successor. Each process rank likewise contributes at most two
internal ranks. Taking inverse images under these shifts preserves
countability, even for sets containing uncountable ordinals.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal Auxiliary

variable {S : Set Ordinal.{0}}

/-- Include a predecessor only when a successor belongs to the given set. -/
private def withPred (S : Set Ordinal.{0}) := S ∪ Order.succ ⁻¹' S

private theorem countable_withPred (hs : S.Countable) : (withPred S).Countable :=
  hs.union (hs.preimage Order.succ_injective)

private theorem mem_withPred {a b : Ordinal.{0}} (lo : a ≤ b) (hi : b ≤ a + 1)
    (hb : b ∈ S) : a ∈ withPred S := by
  rcases lo.eq_or_lt with rfl | lt
  · exact .inl hb
  right
  rw [Set.mem_preimage, Order.succ_eq_add_one, le_antisymm (Order.add_one_le_iff.mpr lt) hi]
  exact hb

/-- Any countable set of process ranks accounts for at most countably many
realized processes. Height zero is treated separately from positive heights. -/
theorem countable_realizedProcesses (hs : S.Countable) : (realizedProcesses S).Countable := by
  let shift := fun α : Ordinal.{0} => ω + 1 + α
  have inj : Function.Injective shift := fun _ _ h => add_left_cancel h
  have heights := ((countable_withPred hs).preimage inj).insert 0
  have paths := heights.biUnion fun α _ => WideCount.countable_at_height α
  apply (WideCount.countable_exceptional.union paths).mono
  rintro _ ⟨V,G,sat,hr,rfl⟩
  by_cases sys : ∃ α, InfiniteSystemAt G α
  · obtain ⟨α,h⟩ := sys
    right
    refine Set.mem_iUnion₂.mpr ⟨α,?_,V,G,sat,h,rfl⟩
    by_cases zero : α = 0
    · exact .inl zero
    exact .inr (mem_withPred (rank_lower_of_positive_height sat h zero) (rank_upper_of_height sat h) hr)
  · exact .inl ⟨V,G,sat,sys,rfl⟩

/-- The same estimate for any countable set of internal ranks. -/
theorem countable_internal_union (hs : S.Countable) :
    (⋃ ξ ∈ S, internalProcesses ξ).Countable := by
  apply (countable_realizedProcesses (countable_withPred hs)).mono
  intro P hp
  obtain ⟨ξ,mem,V,G,sat,eq,rfl⟩ := Set.mem_iUnion₂.mp hp
  exact ⟨V,G,sat,mem_withPred (processRank_le_internalRank G)
    (internalRank_le_processRank_add_one G) (eq.symm ▸ mem),rfl⟩

/-- The specified ordinal need not be countable. -/
theorem countable_at_processRank (ξ : Ordinal.{0}) : (realizedProcesses {ξ}).Countable :=
  countable_realizedProcesses (Set.countable_singleton ξ)

theorem countable_at_internalRank (ξ : Ordinal.{0}) : (internalProcesses ξ).Countable := by
  simpa only [Set.biUnion_singleton] using
    countable_internal_union (Set.countable_singleton ξ)

theorem count_processes_le (ξ : Ordinal.{0}) : #(realizedProcesses {ξ}) ≤ ℵ₀ :=
  le_aleph0_iff_set_countable.mpr (countable_at_processRank ξ)

theorem count_internal_le (ξ : Ordinal.{0}) : #(internalProcesses ξ) ≤ ℵ₀ :=
  le_aleph0_iff_set_countable.mpr (countable_at_internalRank ξ)

/-- Both multiplicities vanish outside the possible range of graph ranks. -/
theorem processes_empty_outside_rank_range {ξ : Ordinal.{0}} (out : ξ < ω ∨ (Order.succ 𝔠).ord ≤ ξ) :
    realizedProcesses {ξ} = ∅ ∧ internalProcesses ξ = ∅ := by
  constructor
  · apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨V,G,sat,eq,_⟩
    have e := Set.mem_singleton_iff.mp eq
    rcases out with low | high
    · exact low.not_ge ((omega_le_processRank G sat).trans_eq e)
    · exact high.not_gt (e.symm.trans_lt (ranks_lt_succ_continuum sat).1)
  · apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨V,G,sat,eq,_⟩
    rcases out with low | high
    · exact low.not_ge (((omega_le_processRank G sat).trans
        (processRank_le_internalRank G)).trans_eq eq)
    · exact high.not_gt (eq.symm.trans_lt (ranks_lt_succ_continuum sat).2)

end VCSimpler.FO.TriangleGraph.Wide
