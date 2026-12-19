module

public import VCSimpler.FO.FaceStageCountExact
public import VCSimpler.FO.WideMultiplicityBounds

/-! # Restrictions on the two ranks of a realized graph process -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal Ordinal

/-- The first coordinate reads the process rank on any presenting graph. -/
private theorem rank_of_mem_singleton {V : Type} {G : SimpleGraph V} {θ : Ordinal.{0}}
    (h : graphProcess G ∈ realizedProcesses {θ}) : processRank G = θ := by
  obtain ⟨_,_,_,rank,eq⟩ := h
  exact (congrArg Sigma.fst eq).symm.trans (Set.mem_singleton_iff.mp rank)

/-- On a specified carrier neither rank can exceed the cardinal bound. -/
theorem counts_on_outside (V : Type) (θ : Ordinal.{0}) (big : ¬ θ.card ≤ min #V 𝔠) :
    #(atRankOn V θ) = 0 ∧ #(atInternalOn V θ) = 0 := by
  constructor <;> apply Cardinal.mk_eq_zero_iff.mpr <;> refine ⟨?_⟩
  · rintro ⟨_,⟨G,sat,rfl⟩,h⟩
    rw [← rank_of_mem_singleton h] at big
    exact big (rank_cards_le sat).1
  · rintro ⟨_,⟨G,sat,rfl⟩,h⟩
    rw [← (mem_internalProcesses_iff G sat).mp h] at big
    exact big (rank_cards_le sat).2

/-- Both global fibres are empty above the continuum bound. -/
theorem counts_outside (θ : Ordinal.{0}) (big : ¬ θ.card ≤ 𝔠) :
    #(realizedProcesses {θ}) = 0 ∧ #(internalProcesses θ) = 0 := by
  constructor <;> apply Cardinal.mk_eq_zero_iff.mpr <;> refine ⟨?_⟩
  · rintro ⟨_,_,_,sat,h,_⟩
    rw [← Set.mem_singleton_iff.mp h] at big
    exact big ((rank_cards_le sat).1.trans (min_le_right _ _))
  · rintro ⟨_,_,_,sat,rfl,_⟩
    exact big ((rank_cards_le sat).2.trans (min_le_right _ _))

/-- Read both ranks on the witness on V. Equality forces a nonzero
limit since a successor bound on internal rank bounds process rank
by the predecessor. -/
theorem joint_restriction {V : Type} {θ η : Ordinal.{0}} (ne : (jointOn V θ η).Nonempty) :
    ω ≤ θ ∧ θ.card ≤ min #V 𝔠 ∧ (η = θ + 1 ∨ (η = θ ∧ Order.IsSuccLimit θ)) := by
  obtain ⟨_,⟨⟨G,sat,rfl⟩,hr⟩,hi⟩ := ne
  have r := rank_of_mem_singleton hr
  have i := (mem_internalProcesses_iff G sat).mp hi
  subst θ η
  refine ⟨omega_le_processRank G sat,(rank_cards_le sat).1,?_⟩
  rcases (processRank_le_internalRank G).eq_or_lt with eq | lt
  · refine .inr ⟨eq.symm,?_⟩
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨(omega0_pos.trans_le (omega_le_processRank G sat)).ne',fun δ hδ => ?_⟩
    rw [Order.succ_eq_add_one, ← not_le, eq, internalRank_le_add_one_iff]
    exact hδ.not_ge
  · exact .inl (le_antisymm (internalRank_le_processRank_add_one G) (Order.add_one_le_iff.mpr lt))

end VCSimpler.FO.TriangleGraph.Wide
