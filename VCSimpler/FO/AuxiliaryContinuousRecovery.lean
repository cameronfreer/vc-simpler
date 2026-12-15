module

public import VCSimpler.FO.AuxiliaryContinuousRecoveryCenters
import Mathlib.Topology.LocallyConstant.Basic

/-! # Continuous recovery on all graph models

The increasing enumeration supplies a copy of the decoded structure on ℕ.
At any given graph and tuple, the finitely many center names are locally
constant. A signed existential test then ensures that the recovered bit
is locally constant as well.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph
open TauCeti TauCeti.RelationalConfiguration
open scoped GraphTopology Topology

/-- Decode a T-model on the increasing list of all its centers. -/
noncomputable def graphRecovery (G : NatModel graphTheory) : SModel :=
  ⟨@ofStructure lang ℕ (Recovery.onCenters G.graph (enumerateCenters G)), by
    rw [mem_modelsOfTheory, toStructure_ofStructure]
    exact Recovery.model (enumerateCenters_numbers G) G.satisfies⟩

theorem graphRecovery_toStructure (G : NatModel graphTheory) :
    (graphRecovery G).val.toStructure = Recovery.onCenters G.graph (enumerateCenters G) :=
  toStructure_ofStructure _

/-- The original graph presents the recovered copy with its increasing numbering. -/
theorem graphRecovery_presents (G : NatModel graphTheory) :
    letI := (graphRecovery G).val.toStructure
    Presents G.graph (enumerateCenters G) (reports lang ℕ) := by
  rw [graphRecovery_toStructure]
  let := Recovery.onCenters G.graph (enumerateCenters G)
  let := T2.decode lang G.graph
  have h := enumerateCenters_numbers G
  let e := Recovery.iso h
  have p := (decode_model theory G.graph G.satisfies).2
  have eq : onCenters (enumerateCenters G) (reports lang ℕ) =
      onCenters Subtype.val (reports lang {x // Owner G.graph x}) := by
    funext k d
    apply propext
    constructor
    · rintro ⟨c, rfl, hc⟩
      exact ⟨e ∘ c, rfl, (reports_equiv e k c).mp hc⟩
    · rintro ⟨c, rfl, hc⟩
      refine ⟨e.symm ∘ c, ?_, (reports_equiv e.symm k c).mp hc⟩
      funext i
      exact congrArg Subtype.val (e.apply_symm_apply (c i))
  exact ⟨p.laws, h.1, h.2, eq.symm ▸ p.sound, eq.symm ▸ p.ext⟩

theorem graphRecovery_eval_iff (G : NatModel graphTheory) {n : ℕ}
    (R : lang.Relations n) (x : Fin n → ℕ) (s : Bool) :
    (graphRecovery G).val.eval (atom R x) = s ↔
      letI := HubFormulas.model G.graph
      (T2.literal R s).Realize (enumerateCenters G ∘ x) := by
  let := (graphRecovery G).val.toStructure
  rw [T2.read (graphRecovery_presents G), toStructure_relMap, ← Bool.eq_iff_iff]

theorem continuous_graphRecovery : Continuous graphRecovery := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply RelationalConfiguration.continuous_iff.mpr
  intro a
  induction a using Atom.induction_atom with
  | h R x =>
    rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_eventually_eq]
    intro G
    let s := (graphRecovery G).val.eval (atom R x)
    have coords : Continuous (fun H => enumerateCenters H ∘ x) :=
      continuous_pi fun i => (continuous_apply (x i)).comp continuous_enumerateCenters
    have names := ((IsLocallyConstant.iff_continuous _).mpr coords).eventually_eq G
    have test := (isOpen_literal R s (enumerateCenters G ∘ x)).preimage
      (GraphTopology.graph_embedding (T := graphTheory)).continuous
    have near := test.eventually_mem (x := G) ((graphRecovery_eval_iff G R x s).mp rfl)
    refine (names.and near).mono fun H h => (graphRecovery_eval_iff H R x s).mpr ?_
    rw [h.1]
    exact h.2

/-- Recovery preserves and reflects graph isomorphism on the whole T-model space. -/
theorem graphRecovery_iso_iff (G H : NatModel graphTheory) :
    Nonempty (G.graph ≃g H.graph) ↔
      isoSetoid lang ℕ (graphRecovery G).val (graphRecovery H).val :=
  (@Presents.structure_iff _ _ _ _ _ _ _ _ lang _ (graphRecovery G).val.toStructure
    (graphRecovery H).val.toStructure (graphRecovery_presents G) (graphRecovery_presents H)
    _ _ _ _ _).trans isoSetoid_apply.symm

/-- The recovered model is literally the input when starting with the even numbering. -/
@[simp] theorem graphRecovery_graphReduction (M : SModel) :
    graphRecovery (graphReduction M) = M := by
  apply Subtype.ext
  apply RelationalConfiguration.ext
  intro a
  induction a using Atom.induction_atom with
  | h R x =>
    apply (graphRecovery_eval_iff _ R x _).mpr
    rw [enumerateCenters_graphReduction]
    let := M.val.toStructure
    exact (T2.read (graphOfConfiguration_presents M.val) R _ x).mpr (toStructure_relMap M.val R x)

theorem graphRecovery_leftInverse : Function.LeftInverse graphRecovery graphReduction :=
  graphRecovery_graphReduction

/-- Starting from a graph, rebuilding it gives an isomorphic graph. The isomorphism
can send every even address to the corresponding center of the original graph. -/
theorem graphReduction_graphRecovery_iso (G : NatModel graphTheory) :
    ∃ e : (graphReduction (graphRecovery G)).graph ≃g G.graph,
      ∀ n, e (centerNumber n) = enumerateCenters G n := by
  let := (graphRecovery G).val.toStructure
  exact (graphOfConfiguration_presents (graphRecovery G).val).lift_structure
    (graphRecovery_presents G) (Language.Equiv.refl lang ℕ)

end VCSimpler.FO.Auxiliary
