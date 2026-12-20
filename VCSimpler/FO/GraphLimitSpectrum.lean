module

public import VCSimpler.FO.GraphLimitCounts

/-! # Numbers and minimum carrier sizes of graph segments -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal Cardinal

variable {V : Type} {G : SimpleGraph V} {δ : Ordinal.{0}}

/-- The number of realized segments at any nonzero limit, including ω. -/
theorem graphSegmentsAt_card (lim : Order.IsSuccLimit δ) :
    #(graphSegmentsAt δ) =
      if δ = ω then 1 else min (Cardinal.lift.{1} δ.card) (Order.succ 𝔠) := by
  rcases (omega0_le_of_isSuccLimit lim).eq_or_lt with rfl | gt
  · rw [ite_eq_left rfl,graphSegmentsAt_count_omega]
  rw [ite_eq_right gt.ne',graphSegmentsAt_count lim gt]

/-- The number of realized segments at any nonzero limit on one
specified infinite carrier. -/
theorem segmentsAtOn_card (V : Type) [Infinite V] (lim : Order.IsSuccLimit δ) :
    #(segmentsAtOn V δ) =
      if δ = ω then 1 else
        min (Cardinal.lift.{1} δ.card) (Cardinal.lift.{1} (Order.succ (min #V 𝔠))) := by
  rcases (omega0_le_of_isSuccLimit lim).eq_or_lt with rfl | gt
  · rw [ite_eq_left rfl,segmentsAtOn_count_omega]
  rw [ite_eq_right gt.ne',segmentsAtOn_count V lim gt]

/-- Truncation at a nonzero limit changes the minimum carrier size
from the cardinality of the rank to the smaller of the two cardinalities. -/
theorem graphSegmentAt_mem_on_iff (Y : Type) (lim : Order.IsSuccLimit δ)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory) :
    graphSegmentAt G δ ∈ segmentsAtOn Y δ ↔ min (processRank G).card δ.card ≤ #Y := by
  have occurs : graphSegmentAt G δ ∈ segmentsAtOn Y δ ↔
      #(extensionsAtOn Y (graphSegmentAt G δ)) ≠ 0 := by
    rw [mk_ne_zero_iff]
    exact ⟨fun ⟨A,t,eq⟩ => ⟨_,A,t,eq,rfl⟩,fun ⟨_,A,t,eq,_⟩ => ⟨A,t,eq⟩⟩
  rw [occurs,extensionsAtOn_count_of_limit Y lim sat]
  split
  · rename_i room
    apply iff_of_true _ room
    split
    · exact one_ne_zero
    rw [Cardinal.lift_succ]
    exact (lt_of_le_of_lt (bot_le : (0 : Cardinal.{1}) ≤ _) (Order.lt_succ _)).ne'
  rename_i small
  exact iff_of_false (not_not.mpr rfl) small

end VCSimpler.FO.TriangleGraph.Wide
