module

public import VCSimpler.FO.EncodeBound
public import VCSimpler.FO.RankComparison

/-! # Exact rank transfer from ω² onwards -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal TauCeti CutLift

variable {α β : Ordinal.{0}} {V : Type} {G : SimpleGraph V}

private theorem rank_eq (lo : β ≤ α) (hi : α ≤ ω + β) (h : ω * ω ≤ α ∨ ω * ω ≤ β) :
    α = β := by
  have absorb : ω + α = α := add_eq_right_iff_mul_omega0_le.mpr (h.elim id (·.trans lo))
  exact le_antisymm ((add_le_add_iff_left ω).mp (absorb.trans_le hi)) lo

private theorem square_le : (ω : Ordinal.{0}) * ω ≤ ω₁ :=
  (isPrincipal_mul_omega 1 omega0_lt_omega_one omega0_lt_omega_one).le

private theorem at_omega_one (eq : ω * ω ≤ α ∨ ω * ω ≤ β → α = β) :
    α = ω₁ ↔ β = ω₁ :=
  ⟨fun h => (eq (.inl (square_le.trans h.ge))).symm.trans h,
   fun h => (eq (.inr (square_le.trans h.ge))).trans h⟩

private theorem high_process (le : β ≤ α + 1) (high : ω₁ ≤ β) : ω * ω ≤ α :=
  square_le.trans (le_of_not_gt fun h => (high.trans le).not_gt
    ((Cardinal.isSuccLimit_omega 1).add_one_lt h))

section Graph

variable (g : letI := model G; V ⊨ Auxiliary.graphTheory)
include g

theorem processRank_eq_decode_rank :
    letI := T2.decode Auxiliary.lang G
    ω * ω ≤ processRank G ∨ ω * ω ≤ selfStabilizationOrdinal (L := Auxiliary.lang) (Center G) →
      processRank G = selfStabilizationOrdinal (L := Auxiliary.lang) (Center G) :=
  rank_eq (decode_rank_le_processRank g) (processRank_le_omega_add_decode_rank g)

theorem graphInternalRank_eq_decode_internalRank :
    letI := T2.decode Auxiliary.lang G
    ω * ω ≤ graphInternalRank G ∨ ω * ω ≤ internalScottRank (L := Auxiliary.lang) (Center G) →
      graphInternalRank G = internalScottRank (L := Auxiliary.lang) (Center G) :=
  rank_eq (decode_internalRank_le_graphInternalRank g)
    (graphInternalRank_le_omega_add_decode_internalRank g)

theorem processRank_eq_omega_one_iff :
    letI := T2.decode Auxiliary.lang G
    processRank G = ω₁ ↔ selfStabilizationOrdinal (L := Auxiliary.lang) (Center G) = ω₁ :=
  at_omega_one (processRank_eq_decode_rank g)

theorem graphInternalRank_eq_omega_one_iff :
    letI := T2.decode Auxiliary.lang G
    graphInternalRank G = ω₁ ↔ internalScottRank (L := Auxiliary.lang) (Center G) = ω₁ :=
  at_omega_one (graphInternalRank_eq_decode_internalRank g)

/-- The decoded structure realizes both uncountable ranks simultaneously. -/
theorem auxiliary_of_uncountable_rank (high : ω₁ ≤ graphInternalRank G) :
    ∃ (M : Type) (_ : Auxiliary.lang.Structure M), M ⊨ Auxiliary.theory ∧
      selfStabilizationOrdinal (L := Auxiliary.lang) M = processRank G ∧
      internalScottRank (L := Auxiliary.lang) M = graphInternalRank G := by
  have h := high_process (internalRank_le_processRank_add_one G) high
  exact ⟨Center G, T2.decode Auxiliary.lang G, (decode_model Auxiliary.theory G g).1,
    (processRank_eq_decode_rank g (.inl h)).symm,
    (graphInternalRank_eq_decode_internalRank g (.inl (square_le.trans high))).symm⟩

end Graph

/-- A wide presentation realizes both ranks of the given auxiliary model. -/
theorem graph_of_uncountable_rank {M : Type} [Auxiliary.lang.Structure M]
    (s : M ⊨ Auxiliary.theory) (high : ω₁ ≤ internalScottRank (L := Auxiliary.lang) M) :
    ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
      processRank G = selfStabilizationOrdinal (L := Auxiliary.lang) M ∧
      graphInternalRank G = internalScottRank (L := Auxiliary.lang) M := by
  have : Uncountable M := not_countable_iff.mp fun _ =>
    high.not_gt (internalScottRank_lt_omega_one (L := Auxiliary.lang) (M := M))
  obtain ⟨B, c, diff, dense, _⟩ := biclique_codes M
  obtain ⟨G, p, _⟩ := present le_rfl (reports Auxiliary.lang M) (B ∅) (c ∅) (diff ∅) (dense ∅)
  have g := (p.model_iff Auxiliary.theory).mpr s
  let := T2.decode Auxiliary.lang G
  obtain ⟨e⟩ := Auxiliary.present_iso p
  have h := high_process internalScottRank_le_succ_selfStabilizationOrdinal high
  refine ⟨_, G, g, ?_, ?_⟩
  · rw [e.selfStabilizationOrdinal_eq]
    exact processRank_eq_decode_rank g (.inr (h.trans e.selfStabilizationOrdinal_eq.le))
  · rw [e.internalScottRank_eq]
    exact graphInternalRank_eq_decode_internalRank g
      (.inr (square_le.trans (high.trans e.internalScottRank_eq.le)))

end VCSimpler.FO.TriangleGraph.Wide
