module

public import VCSimpler.FO.FaceMultiplicity

/-! # Joint multiplicities at the least process rank -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal Ordinal

/-- On every infinite carrier the prime process is the unique process
of rank pair (ω, ω). The other processes of rank ω have internal rank
ω + 1 and are countably infinite in number. -/
theorem joint_omega (V : Type) [Infinite V] :
    #(jointOn V ω ω) = 1 ∧ #(jointOn V ω (ω + 1)) = ℵ₀ := by
  have base : internalProcesses ω ⊆ realizedProcesses {ω} := by
    rintro _ ⟨W,G,sat,rank,rfl⟩
    exact ⟨W,G,sat,le_antisymm ((processRank_le_internalRank G).trans_eq rank)
      (omega_le_processRank G sat),rfl⟩
  have next : internalProcesses (ω + 1) ⊆ realizedProcesses {ω} := by
    rw [internalProcesses_succ]
    exact Set.sdiff_subset
  unfold jointOn
  rw [countable_rank_eq_on V omega0_lt_omega_one, Set.inter_eq_self_of_subset_right base,
    Set.inter_eq_self_of_subset_right next]
  exact ⟨count_internal_omega,count_internal_omega_add_one⟩

end VCSimpler.FO.TriangleGraph.Wide
