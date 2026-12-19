module

public import VCSimpler.FO.FaceStageCountExact
public import VCSimpler.FO.FaceTailModel
public import VCSimpler.FO.WideMultiplicityBounds

/-! # Uncountable rank multiplicities from the tail construction -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal Ordinal

/-- A limit is witnessed in both coordinates by the same exhausted system.
At a successor, use the tail construction at that rank and its predecessor. -/
private theorem joint_pairs_of_tail (V : Type) (θ : Ordinal.{0}) (high : ω₁ ≤ θ)
    (fit : θ.card ≤ min #V 𝔠) :
    ∃ r s, #(jointOn V θ s) = ℵ₀ ∧ #(jointOn V r θ) = ℵ₀ := by
  rcases zero_or_succ_or_isSuccLimit θ with rfl | ⟨α,rfl⟩ | lim
  · exact ((omega0_pos.trans omega0_lt_omega_one).not_ge high).elim
  · have prev := (Cardinal.isSuccLimit_omega 1).le_succ_iff.mp high
    have room := (Ordinal.card_le_card (Order.le_succ α)).trans fit
    refine ⟨α,_,joint_succ V _ high fit,?_⟩
    rw [Order.succ_eq_add_one]
    exact joint_succ V α prev room
  · have joint := (counts_at_uncountable_limit V high lim
      (fit.trans (min_le_right _ _)) (fit.trans (min_le_left _ _))).1
    exact ⟨θ,θ,joint,joint⟩

/-- Both uncountable rank multiplicities on any sufficiently large carrier. -/
theorem uncountable_counts_on (V : Type) (θ : Ordinal.{0}) (high : ω₁ ≤ θ)
    (fit : θ.card ≤ min #V 𝔠) :
    #(atRankOn V θ) = ℵ₀ ∧ #(atInternalOn V θ) = ℵ₀ := by
  obtain ⟨r,s,proc,internal⟩ := joint_pairs_of_tail V θ high fit
  constructor
  · exact le_antisymm ((mk_le_mk_of_subset Set.inter_subset_right).trans (count_processes_le θ))
      (proc.ge.trans (mk_le_mk_of_subset Set.inter_subset_left))
  · exact le_antisymm ((mk_le_mk_of_subset Set.inter_subset_right).trans (count_internal_le θ))
      (internal.ge.trans (mk_le_mk_of_subset (fun _ h => ⟨h.1.1,h.2⟩)))

/-- Both uncountable rank multiplicities across all carriers. -/
theorem uncountable_counts (θ : Ordinal.{0}) (high : ω₁ ≤ θ) (fit : θ.card ≤ 𝔠) :
    #(realizedProcesses {θ}) = ℵ₀ ∧ #(internalProcesses θ) = ℵ₀ := by
  obtain ⟨r,s,proc,internal⟩ :=
    joint_pairs_of_tail θ.ToType θ high (le_min (by simp) fit)
  exact ⟨(counts_of_jointOn proc).2.1,(counts_of_jointOn internal).2.2⟩

end VCSimpler.FO.TriangleGraph.Wide
