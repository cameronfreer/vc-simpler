module

public import VCSimpler.FO.WideCount
public import VCSimpler.FO.OrbitCounts
public import VCSimpler.FO.MaximalSpectrum

/-! # Countable-rank processes on each infinite graph carrier -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal TauCeti Auxiliary

variable {V W : Type} {ξ : Ordinal.{0}}

/-- Increasing the size of the vertex set never loses a process. -/
theorem realizedProcessesOn_mono (room : #W ≤ #V) :
    realizedProcessesOn W ⊆ realizedProcessesOn V := by
  rintro _ ⟨H,h,rfl⟩
  have hw := (graph_partition H h).centers
  have hw' : ℵ₀ ≤ #W := (aleph0_le_mk {x // Owner H x}).trans (mk_subtype_le _)
  by_cases cnt : Countable V
  · obtain ⟨e⟩ := Cardinal.eq.mp (le_antisymm (mk_le_aleph0.trans hw') room)
    let := HubFormulas.model H
    have same : GraphClass graphTheory H H := (graphProcess_eq_iff h).mp rfl
    have same' := same.of_iso (SimpleGraph.Iso.comap e H)
    exact ⟨_,same'.1,(graphProcess_eq_iff same'.1).mpr same'⟩
  have : Uncountable V := ⟨cnt⟩
  obtain ⟨q⟩ := mk_ne_zero_iff.mp
    ((maximal_scott_class H h room).trans_ne (power_ne_zero _ two_ne_zero))
  exact ⟨q.out.val,q.out.property.1,(graphProcess_eq_iff q.out.property.1).mpr q.out.property⟩

theorem realizedProcessesOn_eq (V : Type) :
    realizedProcessesOn V = realizedProcessesOfSize #V := by
  refine Set.Subset.antisymm (realizedProcessesOn_subset V) ?_
  rintro _ ⟨W,H,h,size,rfl⟩
  exact realizedProcessesOn_mono size.le ⟨_,h,rfl⟩

/-- Once the vertex type is infinite, it realizes every process of
countable rank, regardless of the cardinality of the original witness. -/
theorem countable_rank_subset (V : Type) [Infinite V] :
    realizedProcesses (Set.Iio ω₁) ⊆ realizedProcessesOn V := by
  rintro _ ⟨W,H,h,lt,rfl⟩
  obtain ⟨M,same⟩ := (processRank_lt_iff h).mp lt
  rw [(graphProcess_eq_iff h).mpr same]
  exact realizedProcessesOn_mono (mk_nat.le.trans (aleph0_le_mk V)) ⟨_,M.satisfies,rfl⟩

theorem countable_rank_eq_on (V : Type) [Infinite V] (lt : ξ < ω₁) :
    realizedProcessesOn V ∩ realizedProcesses {ξ} = realizedProcesses {ξ} := by
  apply Set.inter_eq_self_of_subset_right
  rintro _ ⟨W,H,h,eq,rfl⟩
  exact countable_rank_subset V ⟨W,H,h,(Set.mem_singleton_iff.mp eq).trans_lt lt,rfl⟩

theorem countable_internal_eq_on (V : Type) [Infinite V] (lt : ξ < ω₁) :
    realizedProcessesOn V ∩ internalProcesses ξ = internalProcesses ξ := by
  apply Set.inter_eq_self_of_subset_right
  rintro _ ⟨W,H,h,eq,rfl⟩
  exact countable_rank_subset V ⟨W,H,h,(processRank_le_internalRank H).trans_lt
    (eq.trans_lt lt),rfl⟩

end VCSimpler.FO.TriangleGraph.Wide
