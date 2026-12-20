module

public import VCSimpler.FO.GraphLimitAgreementBase
import VCSimpler.FO.WideRankFormula
import VCSimpler.FO.GraphReflection
import VCSimpler.FO.EncodeRank
import VCSimpler.FO.InitialCut
import VCSimpler.FO.SurvivorAgreement

/-! # The initial shift at countable limit cuts

For example, at ω + ω the required deletion height is ω. Use countable
reflections to obtain total order and unused-set bijections, then start
the label game at depth ω + 1.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

variable {V W : Type} {δ : Ordinal.{0}} {G : SimpleGraph V} {H : SimpleGraph W}
variable {α β ξ : Ordinal.{0}}

/-- A possible final successor in the rank formula cannot reach a new limit.
Ordinal subtraction here removes the initial segment of type ω + 1. -/
theorem limit_le_processRank_iff_height (lim : Order.IsSuccLimit δ)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sys : Auxiliary.InfiniteSystemAt G α) :
    δ ≤ processRank G ↔ δ - (ω + 1) ≤ α := by
  rw [Ordinal.sub_le]
  refine ⟨fun high => ?_, fun le => le.trans (rank_lower_of_height sat sys)⟩
  by_contra! low
  exact (lim.add_one_lt low).not_ge (high.trans (rank_upper_of_height sat sys))

open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph
attribute [local instance] Auxiliary.LabelRead.decoded Auxiliary.LabelRead.centerDec

/-- On countable carriers the comparison retains the full initial depth. -/
theorem agreement_of_le_heights_countable [Countable V] [Countable W]
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (sys : Auxiliary.InfiniteSystemAt G α) (sys' : Auxiliary.InfiniteSystemAt H β)
    (hs : ξ ≤ α) (ht : ξ ≤ β) (eq : Auxiliary.unusedCount G = Auxiliary.unusedCount H) :
    @BFEquiv lang _ V W (model G) (model H) (ω + 1 + ξ) 0 Fin.elim0 Fin.elim0 := by
  obtain ⟨A,c,p,hp,_,left⟩ := sys
  obtain ⟨B,d,q,hq,_,right⟩ := sys'
  obtain ⟨e⟩ := A.order.exists_thresholdIso B.order
    ((A.order.tailCase_empty_iff.mpr c).trans (B.order.tailCase_empty_iff.mpr d).symm)
  obtain ⟨u⟩ := Auxiliary.Exceptional.unused_equiv (M := Center G) (N := Center H) eq
  let h := Auxiliary.CutLift.Concrete.strategy
    (Auxiliary.CutLift.Concrete.continuation_exists A B c d hp hq e)
    (Auxiliary.CutLift.Concrete.continuation_exists B A d c hq hp e.symm)
  obtain ⟨w,ready⟩ := h.initial ξ
  apply graph_bf_empty_of_decoded sat sat'
  refine ready.add_depth u ?_ left right hs ht _ _ (fun i => Fin.elim0 i)
  rintro _ ⟨C,rfl⟩
  exact fun _ _ pairs => C.initial_bf u pairs

private theorem reflect_system (lim : Order.IsSuccLimit δ) (large : ω + ω ≤ δ)
    (small : δ < ω₁) (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sys : Auxiliary.InfiniteSystemAt G α) (high : δ ≤ processRank G) :
    ∃ (U : Set V) (_ : Countable U) (β : Ordinal.{0}),
      (letI := model (G.induce U); U ⊨ Auxiliary.graphTheory) ∧
      Auxiliary.InfiniteSystemAt (G.induce U) β ∧ δ - (ω + 1) ≤ β ∧
      Auxiliary.unusedCount G = Auxiliary.unusedCount (G.induce U) ∧
      graphSegmentAt G δ = graphSegmentAt (G.induce U) δ := by
  let := model G
  obtain ⟨U,b,cnt,_,_,satU,agree⟩ := graph_reflection G (le_self_add.trans large) small
    (fun γ lt => countable_bfTupleSetoid G sat γ (lt.trans small)) sat Fin.elim0
  let := model (G.induce U)
  rw [Subsingleton.elim b Fin.elim0] at agree
  have test : WideCount.testDepth ≤ δ := by
    have step {x : Ordinal.{0}} (hx : x < δ) := lim.add_one_lt hx
    simp only [WideCount.testDepth,zero_add,← add_assoc]
    exact (step (step (step (step ((lt_add_of_pos_right ω omega0_pos).trans_le large))))).le
  obtain ⟨β,sysU⟩ := WideCount.infinite_path_of_agree satU (agree.mono test) sys
  have eq := (graphSegmentAt_eq_iff G (G.induce U) lim).mpr agree
  refine ⟨U,cnt,β,satU,sysU,(limit_le_processRank_iff_height lim satU sysU).mp ?_,
    unusedCount_of_agree (agree.mono large),eq⟩
  rcases segmentAt_eq_imp lim large sat eq with same | both
  · exact high.trans (congrArg Sigma.fst same).le
  · exact both.2.1

/-- Reflection preserves high rank and infinite path systems at every
countable limit strictly above ω, regardless of the original carriers. -/
theorem highSegmentAt_eq_of_countable_cut (lim : Order.IsSuccLimit δ) (large : ω + ω ≤ δ)
    (small : δ < ω₁)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (sys : Auxiliary.InfiniteSystemAt G α) (sys' : Auxiliary.InfiniteSystemAt H β)
    (high : δ ≤ processRank G) (high' : δ ≤ processRank H)
    (eq : Auxiliary.unusedCount G = Auxiliary.unusedCount H) :
    graphSegmentAt G δ = graphSegmentAt H δ := by
  obtain ⟨U,_,_,g,a,ha,e,x⟩ := reflect_system lim large small sat sys high
  obtain ⟨T,_,_,k,b,hb,f,y⟩ := reflect_system lim large small sat' sys' high'
  refine x.trans (Eq.trans ((graphSegmentAt_eq_iff (G.induce U) (H.induce T) lim).mpr ?_) y.symm)
  have mid := agreement_of_le_heights_countable g k a b ha hb (e.symm.trans (eq.trans f))
  rwa [Ordinal.add_sub_cancel_of_le (show ω + 1 ≤ δ from
    (add_le_add le_rfl one_lt_omega0.le).trans large)] at mid

end VCSimpler.FO.TriangleGraph.Wide
