module

public import VCSimpler.FO.GraphLimitAgreementMoves
public import VCSimpler.FO.GraphLimitAgreementShift
public import VCSimpler.FO.ExceptionalAnchor
public import VCSimpler.FO.FiniteSurvivorBound
import VCSimpler.FO.WideCountExceptional

/-! # Classifying graph segments at limit cuts

At ω all graph models agree by completeness. Every larger limit
contains ω + ω, by which point each exceptional process has stabilized.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

variable {V W : Type} {δ : Ordinal.{0}} {G : SimpleGraph V} {H : SimpleGraph W}
variable {α : Ordinal.{0}}

/-- At an uncountable cut the initial shift is absorbed. -/
theorem limit_le_processRank_iff_height_of_uncountable (lim : Order.IsSuccLimit δ)
    (unc : ω₁ ≤ δ) (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sys : Auxiliary.InfiniteSystemAt G α) :
    δ ≤ processRank G ↔ δ ≤ α := by
  have absorb : ω + 1 + δ = δ := (isPrincipal_add_omega 1).add_eq_right_of_le
    ((Cardinal.isSuccLimit_omega 1).add_one_lt omega0_lt_omega_one) unc
  rw [limit_le_processRank_iff_height lim sat sys, Ordinal.sub_le]
  exact (show δ ≤ ω + 1 + α ↔ ω + 1 + δ ≤ ω + 1 + α by rw [absorb]).trans
    (add_le_add_iff_left _)

/-- All exceptions have a finite bound beyond ω. The finite bound may
depend on the model. -/
theorem exceptional_rank_lt (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (miss : ¬ ∃ α, Auxiliary.InfiniteSystemAt G α) :
    processRank G < ω + ω := by
  obtain ⟨M,exc,eq⟩ := WideCount.exceptional_representative sat miss
  have rk : processRank M.graph = processRank G := congrArg Sigma.fst eq
  rw [← rk]
  by_cases path : ∃ α, Auxiliary.GraphHeight M.graph α
  · exact processRank_lt_of_finite_survivors M.satisfies path exc
  exact processRank_lt_of_no_path M.satisfies path

/-- The number of unused centers, identifying all infinite counts,
is a complete invariant of high segments above ω. -/
theorem highSegmentAt_eq_iff (lim : Order.IsSuccLimit δ) (large : ω + ω ≤ δ)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (high : δ ≤ processRank G) (high' : δ ≤ processRank H) :
    graphSegmentAt G δ = graphSegmentAt H δ ↔
      Auxiliary.unusedCount G = Auxiliary.unusedCount H := by
  have path {U : Type} {A : SimpleGraph U} (t : letI := model A; U ⊨ Auxiliary.graphTheory)
      (h : δ ≤ processRank A) : ∃ γ, Auxiliary.InfiniteSystemAt A γ := by
    by_contra miss
    exact (large.trans h).not_gt (exceptional_rank_lt t miss)
  obtain ⟨_,sys⟩ := path sat high
  obtain ⟨_,sys'⟩ := path sat' high'
  let := model G
  let := model H
  constructor
  · intro eq
    exact unusedCount_of_agree (((graphSegmentAt_eq_iff G H lim).mp eq).mono large)
  intro eq
  rcases lt_or_ge δ ω₁ with small | unc
  · exact highSegmentAt_eq_of_countable_cut lim large small sat sat' sys sys' high high' eq
  exact (graphSegmentAt_eq_iff G H lim).mpr (agreement_of_le_heights sat sat' sys sys'
    ((limit_le_processRank_iff_height_of_uncountable lim unc sat sys).mp high)
    ((limit_le_processRank_iff_height_of_uncountable lim unc sat' sys').mp high') eq)

/-- At ω all models agree. Above ω the segment determines either the
full process or the unused count together with the fact that the rank
reaches the cut. -/
theorem graphSegmentAt_eq_iff_of_limit (lim : Order.IsSuccLimit δ)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory) :
    graphSegmentAt G δ = graphSegmentAt H δ ↔ δ = ω ∨ graphProcess G = graphProcess H ∨
      (δ ≤ processRank G ∧ δ ≤ processRank H ∧
        Auxiliary.unusedCount G = Auxiliary.unusedCount H) := by
  rcases (omega0_le_of_isSuccLimit lim).eq_or_lt with rfl | gt
  · exact iff_of_true (segmentAt_omega sat sat') (.inl rfl)
  rw [or_iff_right gt.ne']
  have large := add_omega_le_of_lt_limit lim gt
  refine ⟨segmentAt_eq_imp lim large sat, ?_⟩
  rintro (same | ⟨g,h,eq⟩)
  · exact segmentAt_eq_of_process_eq δ sat same
  exact (highSegmentAt_eq_iff lim large sat sat' g h).mpr eq

end VCSimpler.FO.TriangleGraph.Wide
