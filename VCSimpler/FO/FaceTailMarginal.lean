module

public import VCSimpler.FO.FaceTailRank
public import VCSimpler.FO.FaceTailBounds

/-! # Individual process and internal rank multiplicities at all infinite ranks -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal Ordinal
open scoped Classical

/-- At countable infinite ranks the only exception to countable multiplicity
is the unique process of internal rank ω. -/
private theorem countable_marginals {θ : Ordinal.{0}} (high : ω ≤ θ) (small : θ < ω₁) :
    #(realizedProcesses {θ}) = ℵ₀ ∧ #(internalProcesses θ) = (if θ = ω then 1 else ℵ₀) := by
  rcases high.eq_or_lt with rfl | gt
  · rw [ite_eq_left rfl]
    exact ⟨Auxiliary.PrimeModel.count_graph_processes_omega, count_internal_omega⟩
  · rw [ite_eq_right gt.ne']
    exact ⟨count_processes_above_omega gt small, count_internal_above_omega gt small⟩

private theorem countable_card {θ : Ordinal.{0}} (small : θ < ω₁) : θ.card ≤ ℵ₀ := by
  rwa [Ordinal.card_le_iff, succ_aleph0, ord_aleph]

/-- Both rank multiplicities on a fixed infinite carrier. -/
theorem rank_counts_on (V : Type) [Infinite V] (θ : Ordinal.{0}) (high : ω ≤ θ) :
    let count : Cardinal.{1} := if θ.card ≤ min #V 𝔠 then ℵ₀ else 0
    #(atRankOn V θ) = count ∧ #(atInternalOn V θ) = (if θ = ω then 1 else count) := by
  dsimp only
  rcases lt_or_ge θ ω₁ with small | large
  · have fit := (countable_card small).trans (le_min (aleph0_le_mk V) aleph0_le_continuum)
    rw [ite_eq_left fit, atRankOn, atInternalOn, countable_rank_eq_on V small,
      countable_internal_eq_on V small]
    exact countable_marginals high small
  rw [ite_eq_right (omega0_lt_omega_one.trans_le large).ne']
  split
  next fit => exact uncountable_counts_on V θ large fit
  next big => exact counts_on_outside V θ big

/-- Both rank multiplicities across all carriers. -/
theorem rank_counts (θ : Ordinal.{0}) (high : ω ≤ θ) :
    let count : Cardinal.{1} := if θ.card ≤ 𝔠 then ℵ₀ else 0
    #(realizedProcesses {θ}) = count ∧ #(internalProcesses θ) = (if θ = ω then 1 else count) := by
  dsimp only
  rcases lt_or_ge θ ω₁ with small | large
  · rw [ite_eq_left ((countable_card small).trans aleph0_le_continuum)]
    exact countable_marginals high small
  rw [ite_eq_right (omega0_lt_omega_one.trans_le large).ne']
  split
  next fit => exact uncountable_counts θ large fit
  next big => exact counts_outside θ big

end VCSimpler.FO.TriangleGraph.Wide
