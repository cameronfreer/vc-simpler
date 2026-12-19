module

public import VCSimpler.FO.AuxiliaryContinuousPresentation
import VCSimpler.FO.TrianglePrenex
import Mathlib.Topology.LocallyConstant.Basic

/-! # A continuous reduction of isomorphism from S to T

The two signs of each atomic question have existential tests. At the fixed
numbered centers these give open sets for both values of the recovered bit.
The image is closed relative to the space of T-models.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph
open TauCeti TauCeti.RelationalConfiguration
open scoped GraphTopology

/-- Test a specified truth value on the numbered centers. -/
def centerTest (G : SimpleGraph ℕ) (a : Atom lang ℕ) (s : Bool) : Prop :=
  letI := HubFormulas.model G
  (T2.literal a.2.1 s).Realize (centerNumber ∘ a.2.2)

/-- Each signed test is open at every fixed tuple of vertices. -/
theorem isOpen_literal {n : ℕ} (R : lang.Relations n) (s : Bool) (v : Fin n → ℕ) :
    IsOpen {G : SimpleGraph ℕ | letI := HubFormulas.model G; (T2.literal R s).Realize v} := by
  obtain ⟨ψ, hψ, same⟩ := T2.literal_existential R s
  have h := (hψ.isOpen_setOf_realize v (@default (Fin 0 → ℕ) Unique.instInhabited)).preimage
    (NatModel.code_embedding.comp GraphTopology.asModel_embedding).continuous
  convert h using 1
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply]
  rw [NatModel.decode_code]
  exact (same G v).symm

theorem isOpen_centerTest (a : Atom lang ℕ) (s : Bool) :
    IsOpen {G | centerTest G a s} :=
  isOpen_literal a.2.1 s (centerNumber ∘ a.2.2)

theorem centerTest_graphOfConfiguration (c : RelationalConfiguration lang ℕ)
    (a : Atom lang ℕ) (s : Bool) :
    centerTest (graphOfConfiguration c) a s ↔ c.eval a = s := by
  let := c.toStructure
  unfold centerTest
  rw [T2.read (graphOfConfiguration_presents c), toStructure_relMap, Atom.eta, ← Bool.eq_iff_iff]

open Classical in
/-- Read a configuration on the fixed centers. Only its values on the image
of the presentation map are used. -/
noncomputable def readCenters (G : SimpleGraph ℕ) : RelationalConfiguration lang ℕ :=
  RelationalConfiguration.mk fun a => decide (centerTest G a true)

@[simp] theorem readCenters_graphOfConfiguration (c : RelationalConfiguration lang ℕ) :
    readCenters (graphOfConfiguration c) = c := by
  classical
  apply RelationalConfiguration.ext
  intro a
  rw [readCenters, eval_mk, Bool.eq_iff_iff, decide_eq_true_eq, centerTest_graphOfConfiguration]

/-- On the image, either bit value can be witnessed by a finite graph pattern. -/
theorem continuousOn_readCenters : ContinuousOn readCenters (Set.range graphOfConfiguration) := by
  rw [continuousOn_iff_continuous_domRestrict, RelationalConfiguration.continuous_iff]
  intro a
  rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_isOpen_fiber]
  intro s
  have h := (isOpen_centerTest a s).preimage
    (continuous_subtypeVal (p := fun G => G ∈ Set.range graphOfConfiguration))
  convert h using 1
  ext ⟨G, c, rfl⟩
  change (readCenters (graphOfConfiguration c)).eval a = s ↔ centerTest (graphOfConfiguration c) a s
  rw [readCenters_graphOfConfiguration, centerTest_graphOfConfiguration]

theorem isClosedEmbedding_graphOfConfiguration : Topology.IsClosedEmbedding graphOfConfiguration := by
  have : T2Space (SimpleGraph ℕ) :=
    (NatModel.code_embedding.comp GraphTopology.asModel_embedding).t2Space
  exact continuous_graphOfConfiguration.isClosedEmbedding
    (Function.LeftInverse.injective readCenters_graphOfConfiguration)

/-- Auxiliary models on ℕ with the subspace topology of the atomic product. -/
abbrev SModel := ↥(modelsOfTheory (V := ℕ) theory)

/-- A single graph on ℕ for each S-model on ℕ, before passing to isomorphism classes. -/
noncomputable def graphReduction (M : SModel) : NatModel graphTheory :=
  ⟨graphOfConfiguration M.val, (graphOfConfiguration_model_iff M.val).mpr M.property⟩

theorem continuous_graphReduction : Continuous graphReduction :=
  GraphTopology.graph_embedding.continuous_iff.mpr
    (continuous_graphOfConfiguration.comp continuous_subtypeVal)

theorem graphReduction_iso_iff (M N : SModel) :
    isoSetoid lang ℕ M.val N.val ↔ Nonempty ((graphReduction M).graph ≃g (graphReduction N).graph) :=
  (graphOfConfiguration_iso_iff M.val N.val).symm

theorem range_graphReduction :
    Set.range graphReduction = NatModel.graph ⁻¹' Set.range graphOfConfiguration := by
  ext G
  constructor
  · rintro ⟨M, rfl⟩
    exact ⟨M.val, rfl⟩
  · rintro ⟨c, hc⟩
    have h : c ∈ modelsOfTheory theory := by
      apply (graphOfConfiguration_model_iff c).mp
      rw [hc]
      exact G.satisfies
    exact ⟨⟨c, h⟩, NatModel.ext hc⟩

/-- The reduction embeds the S-model space as a relatively closed subspace of T-models. -/
theorem isClosedEmbedding_graphReduction : Topology.IsClosedEmbedding graphReduction := by
  refine ⟨GraphTopology.graph_embedding.of_comp_iff.mp
    (isClosedEmbedding_graphOfConfiguration.isEmbedding.comp .subtypeVal), ?_⟩
  rw [range_graphReduction]
  exact isClosedEmbedding_graphOfConfiguration.isClosed_range.preimage
    GraphTopology.graph_embedding.continuous

/-- The inverse on the image explicitly reads the centers. -/
noncomputable def graphReductionHomeomorph : SModel ≃ₜ Set.range graphReduction where
  toFun M := ⟨graphReduction M, Set.mem_range_self M⟩
  invFun G := ⟨readCenters G.val.graph, by
    obtain ⟨G, M, rfl⟩ := G
    change readCenters (graphOfConfiguration M.val) ∈ modelsOfTheory theory
    rw [readCenters_graphOfConfiguration]
    exact M.property⟩
  left_inv M := Subtype.ext (readCenters_graphOfConfiguration M.val)
  right_inv := by
    rintro ⟨G, M, rfl⟩
    apply Subtype.ext
    exact congrArg graphReduction (Subtype.ext (readCenters_graphOfConfiguration M.val))
  continuous_toFun := continuous_graphReduction.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuousOn_readCenters.comp_continuous
      (GraphTopology.graph_embedding.continuous.comp continuous_subtypeVal) ?_
    intro G
    exact Set.ext_iff.mp range_graphReduction G.val |>.mp G.property

theorem graphReductionHomeomorph_symm_eval_iff (G : Set.range graphReduction)
    (a : Atom lang ℕ) (s : Bool) :
    (graphReductionHomeomorph.symm G).val.eval a = s ↔ centerTest G.val.graph a s := by
  obtain ⟨G, M, rfl⟩ := G
  change (readCenters (graphOfConfiguration M.val)).eval a = s ↔
    centerTest (graphOfConfiguration M.val) a s
  rw [readCenters_graphOfConfiguration, centerTest_graphOfConfiguration]

end VCSimpler.FO.Auxiliary
