module

public import VCSimpler.FO.UncountableAgreement

/-! # Graph Scott processes at all countable depths -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

variable {V W : Type}

/-- The realized graph levels strictly below the first uncountable ordinal. -/
def graphSegment (G : SimpleGraph V) :=
  fun i : Set.Iio (ω₁ : Ordinal.{0}) => graphLevel G i.val

private theorem graphLevel_subset_of_agreement (G : SimpleGraph V) (H : SimpleGraph W)
    (h : @BFEquiv lang _ V W (model G) (model H) (ω₁ : Ordinal.{0}) 0 Fin.elim0 Fin.elim0)
    (i : Set.Iio (ω₁ : Ordinal.{0})) :
    ∀ n, graphLevel G i.val n ⊆ graphLevel H i.val n := by
  let := model G
  let := model H
  apply (graphLevel_subset_iff G H i.val).mpr
  intro n a
  have lt := (Cardinal.isSuccLimit_omega 1).add_natCast_lt i.property n
  obtain ⟨b,m⟩ := (h.mono lt.le).exists_bfEquiv_append n a
  exact ⟨b,by simpa only [Function.comp_def, Fin.append_right] using m.comp (Fin.natAdd 0)⟩

/-- Empty-tuple agreement at ω₁ recovers every finite arity below ω₁
because adding finitely many moves to a countable depth stays below the cut. -/
theorem graphSegment_eq_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    graphSegment G = graphSegment H ↔
      @BFEquiv lang _ V W (model G) (model H) (ω₁ : Ordinal.{0}) 0 Fin.elim0 Fin.elim0 := by
  let := model G
  let := model H
  constructor
  · intro eq
    apply (BFEquiv.limit (Cardinal.isSuccLimit_omega 1) _ _).mpr
    intro δ lt
    have levels : graphLevel G δ = graphLevel H δ := congrFun eq ⟨δ,lt⟩
    obtain ⟨b,hb⟩ := (graphLevel_subset_iff G H δ).mp
      (fun n => (congrFun levels n).subset) 0 Fin.elim0
    rwa [Subsingleton.elim b Fin.elim0] at hb
  · intro h
    funext i n
    exact Set.Subset.antisymm (graphLevel_subset_of_agreement G H h i n)
      (graphLevel_subset_of_agreement H G h.symm i n)

/-- For graph models, truncation identifies distinct processes exactly
when both ranks are uncountable and the unused counts agree. -/
theorem segment_eq_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory) :
    graphSegment G = graphSegment H ↔ graphProcess G = graphProcess H ∨
      (ω₁ ≤ processRank G ∧ ω₁ ≤ processRank H ∧
        Auxiliary.unusedCount G = Auxiliary.unusedCount H) :=
  (graphSegment_eq_iff G H).trans (agreement_omega_one_iff sat sat')

end VCSimpler.FO.TriangleGraph.Wide
