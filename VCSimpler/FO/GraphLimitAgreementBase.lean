module

public import VCSimpler.FO.GraphSegments
import VCSimpler.FO.GraphElementaryRank
import VCSimpler.FO.AuxiliaryConsistency

/-! # Graph processes truncated at a limit ordinal -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

variable {V W : Type} {δ : Ordinal.{0}} {G : SimpleGraph V} {H : SimpleGraph W}

/-- All realized levels strictly below the cut, in every finite arity. -/
def graphSegmentAt (G : SimpleGraph V) (δ : Ordinal.{0}) :=
  fun i : Set.Iio δ => graphLevel G i.val

private theorem subset_of_limit_agreement (lim : Order.IsSuccLimit δ)
    (h : @BFEquiv lang _ V W (model G) (model H) δ 0 Fin.elim0 Fin.elim0)
    (i : Set.Iio δ) : ∀ n, graphLevel G i.val n ⊆ graphLevel H i.val n := by
  let := model G
  let := model H
  apply (graphLevel_subset_iff G H i.val).mpr
  intro n a
  obtain ⟨b,m⟩ := (h.mono (lim.add_natCast_lt i.property n).le).exists_bfEquiv_append n a
  exact ⟨b,by simpa only [Function.comp_def, Fin.append_right] using m.comp (Fin.natAdd 0)⟩

theorem graphSegmentAt_eq_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (lim : Order.IsSuccLimit δ) :
    graphSegmentAt G δ = graphSegmentAt H δ ↔
      @BFEquiv lang _ V W (model G) (model H) δ 0 Fin.elim0 Fin.elim0 := by
  let := model G
  let := model H
  constructor
  · intro eq
    apply (BFEquiv.limit lim _ _).mpr
    intro β lt
    have levels : graphLevel G β = graphLevel H β := congrFun eq ⟨β,lt⟩
    obtain ⟨b,hb⟩ := (graphLevel_subset_iff G H β).mp
      (fun n => (congrFun levels n).subset) 0 Fin.elim0
    rwa [Subsingleton.elim b Fin.elim0] at hb
  · intro h
    funext i n
    exact Set.Subset.antisymm (subset_of_limit_agreement lim h i n)
      (subset_of_limit_agreement lim h.symm i n)

/-- Full process equality gives agreement even at cuts past stabilization. -/
theorem segmentAt_eq_of_process_eq (δ : Ordinal.{0})
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (eq : graphProcess G = graphProcess H) :
    graphSegmentAt G δ = graphSegmentAt H δ := by
  let γ := max δ (max (processRank G) (processRank H))
  have e := (graphThrough_eq_iff (δ := γ)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).mpr ((graphProcess_eq_iff sat).mp eq).2
  funext i
  exact congrFun e ⟨i.val, Set.mem_Iic.mpr ((Set.mem_Iio.mp i.property).le.trans (le_max_left _ _))⟩

/-- Completeness gives a single segment at the first limit. -/
theorem segmentAt_omega (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory) :
    graphSegmentAt G ω = graphSegmentAt H ω := by
  let := model G
  let := model H
  have : Nonempty V := (Auxiliary.graph_partition G sat).centers.nonempty.map Subtype.val
  have : Nonempty W := (Auxiliary.graph_partition H sat').centers.nonempty.map Subtype.val
  have : V ⊨ Auxiliary.graphTheory := sat
  have : W ⊨ Auxiliary.graphTheory := sat'
  apply (graphSegmentAt_eq_iff G H isSuccLimit_omega0).mpr
  apply graph_bf_omega
  intro φ
  let σ : lang.Sentence := φ.relabel Fin.elim0
  have h := (Auxiliary.graphTheory_isComplete.realize_sentence_iff σ V).trans
    (Auxiliary.graphTheory_isComplete.realize_sentence_iff σ W).symm
  simpa only [σ, Sentence.Realize, Formula.realize_relabel,
    Subsingleton.elim (default ∘ Fin.elim0 : Fin 0 → V) Fin.elim0,
    Subsingleton.elim (default ∘ Fin.elim0 : Fin 0 → W) Fin.elim0] using h

/-- A limit contains the whole ω-tail of every smaller rank. -/
theorem add_omega_le_of_lt_limit (lim : Order.IsSuccLimit δ) {α : Ordinal.{0}}
    (lt : α < δ) : α + ω ≤ δ := by
  apply (Ordinal.add_le_iff omega0_ne_zero).mpr
  intro β hβ
  obtain ⟨n,rfl⟩ := lt_omega0.mp hβ
  exact lim.add_natCast_lt lt n

theorem segmentAt_eq_imp (lim : Order.IsSuccLimit δ) (large : ω + ω ≤ δ)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (eq : graphSegmentAt G δ = graphSegmentAt H δ) :
    graphProcess G = graphProcess H ∨ (δ ≤ processRank G ∧ δ ≤ processRank H ∧
      Auxiliary.unusedCount G = Auxiliary.unusedCount H) := by
  let := model G
  let := model H
  have m := (graphSegmentAt_eq_iff G H lim).mp eq
  rw [graphProcess_eq_iff sat]
  rcases lt_or_ge (processRank G) δ with g|g
  · exact .inl ⟨sat,potentialIso_of_bfEquiv_add_omega (δ := processRank G) le_rfl
      (m.mono (add_omega_le_of_lt_limit lim g))⟩
  rcases lt_or_ge (processRank H) δ with h|h
  · exact .inl ⟨sat,(potentialIso_of_bfEquiv_add_omega (δ := processRank H) le_rfl
      (m.symm.mono (add_omega_le_of_lt_limit lim h))).symm⟩
  exact .inr ⟨g,h,unusedCount_of_agree (m.mono large)⟩

end VCSimpler.FO.TriangleGraph.Wide
