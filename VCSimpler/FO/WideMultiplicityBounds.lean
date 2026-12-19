module

public import VCSimpler.FO.ReadBound
public import VCSimpler.FO.WideRank
public import VCSimpler.FO.WideCountExceptional
public import VCSimpler.FO.GraphInternalRank
public import VCSimpler.FO.GraphRank

/-! # Size bounds for both graph ranks on arbitrary carriers

On a path with infinitely many survivors both ranks have the same cardinality
as the height, enlarged to at least ℵ₀. Exceptional processes have representatives
on the naturals.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal Auxiliary

variable {V : Type} {G : SimpleGraph V} {α : Ordinal.{0}}

/-- Both exceptional ranks are countable, even when the graph is uncountable. -/
theorem ranks_lt_omega_one_of_exceptional
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (miss : ¬ ∃ α, InfiniteSystemAt G α) :
    processRank G < ω₁ ∧ graphInternalRank G < ω₁ := by
  obtain ⟨M,_,eq⟩ := WideCount.exceptional_representative sat miss
  have same := (graphProcess_eq_iff M.satisfies).mp eq
  have small := (internalRank_eq_of_class same).symm.trans_lt (internalRank_lt_omega_one M.graph)
  exact ⟨(processRank_le_internalRank G).trans_lt small,small⟩

variable (sat : letI := HubFormulas.model G; V ⊨ graphTheory)

include sat

theorem internal_le_of_height (h : InfiniteSystemAt G α) :
    graphInternalRank G ≤ ω + 1 + α + 1 + 1 :=
  (internalRank_le_processRank_add_one G).trans (add_le_add (rank_upper_of_height sat h) le_rfl)

/-- The finite shifts and the initial ω contribute at most ℵ₀. The lower
bound for the height is only needed when the height is positive. -/
theorem rank_cards_of_height (h : InfiniteSystemAt G α) :
    (processRank G).card = max ℵ₀ α.card ∧
    (graphInternalRank G).card = max ℵ₀ α.card := by
  have base : ℵ₀ ≤ (processRank G).card :=
    card_omega0.ge.trans (Ordinal.card_le_card (omega_le_processRank G sat))
  have lower : max ℵ₀ α.card ≤ (processRank G).card := by
    refine max_le base (Ordinal.card_le_card ?_)
    by_cases zero : α = 0
    · exact zero.le.trans bot_le
    exact le_add_self.trans (rank_lower_of_positive_height sat h zero)
  have high : (graphInternalRank G).card ≤ max ℵ₀ α.card := by
    refine (Ordinal.card_le_card (internal_le_of_height sat h)).trans ?_
    simp only [card_add, card_omega0, card_one]
    have inf : ℵ₀ ≤ max ℵ₀ α.card := le_max_left _ _
    have one := one_le_aleph0.trans inf
    exact add_le_of_le inf (add_le_of_le inf
      (add_le_of_le inf (add_le_of_le inf inf one) (le_max_right _ _)) one) one
  have mid := Ordinal.card_le_card (processRank_le_internalRank G)
  exact ⟨le_antisymm (mid.trans high) lower,le_antisymm high (lower.trans mid)⟩

/-- No separate infinitude hypothesis is needed for the graph carrier. -/
theorem rank_cards_le :
    (processRank G).card ≤ min #V 𝔠 ∧ (graphInternalRank G).card ≤ min #V 𝔠 := by
  let := (graph_partition G sat).centers
  have inf : ℵ₀ ≤ min #V 𝔠 := le_min
    ((aleph0_le_mk {x // Owner G x}).trans (mk_subtype_le _)) aleph0_le_continuum
  suffices bound : (graphInternalRank G).card ≤ min #V 𝔠 from
    ⟨(Ordinal.card_le_card (processRank_le_internalRank G)).trans bound,bound⟩
  by_cases sys : ∃ α, InfiniteSystemAt G α
  · obtain ⟨α,h⟩ := sys
    rw [(rank_cards_of_height sat h).2]
    exact max_le inf h.graphHeight.card_le_min
  refine le_trans ?_ inf
  rw [Ordinal.card_le_iff, succ_aleph0, ord_aleph]
  exact (ranks_lt_omega_one_of_exceptional sat sys).2

/-- Both ranks are strictly below the initial ordinal of the successor
of the smaller of the carrier size and the continuum. -/
theorem ranks_lt_succ_ord :
    processRank G < (Order.succ (min #V 𝔠)).ord ∧
    graphInternalRank G < (Order.succ (min #V 𝔠)).ord :=
  (rank_cards_le sat).imp Ordinal.card_le_iff.mp Ordinal.card_le_iff.mp

theorem ranks_lt_of_size {κ : Cardinal.{0}} (size : #V = κ) :
    processRank G < (Order.succ (min κ 𝔠)).ord ∧
    graphInternalRank G < (Order.succ (min κ 𝔠)).ord := by
  subst κ
  exact ranks_lt_succ_ord sat

/-- Global rank bound when no size for the realization is prescribed. -/
theorem ranks_lt_succ_continuum :
    processRank G < (Order.succ 𝔠).ord ∧ graphInternalRank G < (Order.succ 𝔠).ord := by
  obtain ⟨r,s⟩ := rank_cards_le sat
  exact ⟨Ordinal.card_le_iff.mp (r.trans (min_le_right _ _)),
    Ordinal.card_le_iff.mp (s.trans (min_le_right _ _))⟩

end VCSimpler.FO.TriangleGraph.Wide
