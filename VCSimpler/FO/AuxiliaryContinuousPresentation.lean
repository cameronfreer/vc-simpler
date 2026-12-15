module

public import VCSimpler.FO.AuxiliaryComputablePresentation
public import VCSimpler.FO.TriangleThinness
import Mathlib.Topology.LocallyConstant.Basic

/-! # Continuity of the numbered graph presentation

Every adjacency bit factors through a fixed finite set of atomic questions.
For the space of structures we use the usual product of Boolean values at
well-formed relation instances, setting all unused table entries to false.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph TriangleGraph.Frame.Effective
open TauCeti TauCeti.RelationalConfiguration
open scoped Topology

namespace GraphTopology

/-- A graph with no further theory imposed. -/
def asModel (G : SimpleGraph ℕ) : NatModel ∅ :=
  ⟨G, by let := HubFormulas.model G; infer_instance⟩

/-- Use the adjacency topology of the existing graph model spaces. -/
noncomputable scoped instance adjacencyTopology : TopologicalSpace (SimpleGraph ℕ) :=
  .induced asModel inferInstance

theorem asModel_embedding : Topology.IsEmbedding asModel :=
  ⟨⟨rfl⟩, fun _ _ h => congrArg NatModel.graph h⟩

open Classical in
theorem continuous_iff_adj {X : Type*} [TopologicalSpace X] {f : X → SimpleGraph ℕ} :
    Continuous f ↔ ∀ i j, Continuous (fun x => decide ((f x).Adj i j)) :=
  asModel_embedding.continuous_iff.trans NatModel.continuous_iff_adj

theorem graph_embedding {T : HubFormulas.lang.Theory} :
    Topology.IsEmbedding (NatModel.graph (T := T)) :=
  (NatModel.code_embedding.comp asModel_embedding).of_comp_iff.mp
    (NatModel.code_embedding (T := T))

end GraphTopology

open scoped GraphTopology

namespace GraphQueries

/-- Agreement just on the questions for this pair suffices. -/
theorem adj_iff_of_agree {a b : EffectiveDiagram.Atom → Bool} {p : ℕ × ℕ}
    (h : ∀ d ∈ atoms p, a d = b d) :
    (graphOfDiagram (fun d => a d = true)).Adj p.1 p.2 ↔
      (graphOfDiagram (fun d => b d = true)).Adj p.1 p.2 := by
  let t := (atoms p).filter a
  have ok : ∀ d ∈ atoms p, d ∈ t ↔ a d = true :=
    fun _ hd => List.mem_filter.trans (and_iff_right hd)
  exact (edge_iff ok).symm.trans (edge_iff fun d hd => (ok d hd).trans (by rw [h d hd]))

end GraphQueries

/-- Continuity on the entire Boolean table space, with no correctness assumption. -/
theorem continuous_graphOfDiagram :
    Continuous (fun a : EffectiveDiagram.Atom → Bool => graphOfDiagram (fun d => a d = true)) := by
  apply GraphTopology.continuous_iff_adj.mpr
  intro i j
  rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_eventually_eq]
  intro a
  have same : ∀ᶠ b in 𝓝 a, ∀ d ∈ GraphQueries.atoms (i,j), b d = a d := by
    apply (Filter.eventually_all_finite (GraphQueries.atoms (i,j)).finite_toSet).mpr
    intro d _
    exact ((IsLocallyConstant.iff_continuous _).mpr (continuous_apply d)).eventually_eq a
  exact same.mono fun _ h => decide_eq_decide.mpr (GraphQueries.adj_iff_of_agree h)

/-- A relation symbol with a tuple of the correct length. -/
abbrev RelationInstance := Σ s : EffectiveDiagram.Relation, Fin s.1 → ℕ

def atomicKey (p : RelationInstance) : EffectiveDiagram.Atom :=
  EffectiveDiagram.key (Function.Embedding.refl ℕ) p.1 p.2

theorem atomicKey_injective : Function.Injective atomicKey :=
  EffectiveDiagram.key_injective (Function.Embedding.refl ℕ)

/-- Extend a configuration by false at malformed keys. -/
noncomputable def atomicTable (c : RelationalConfiguration lang ℕ) : EffectiveDiagram.Atom → Bool :=
  Function.extend atomicKey (fun p => c.eval (atom p.1.2 p.2)) (fun _ => false)

theorem atomicTable_key (c : RelationalConfiguration lang ℕ) (p : RelationInstance) :
    atomicTable c (atomicKey p) = c.eval (atom p.1.2 p.2) :=
  atomicKey_injective.extend_apply _ _ _

theorem atomicTable_correct (c : RelationalConfiguration lang ℕ) :
    @Correct c.toStructure (fun d => atomicTable c d = true) := by
  intro n R v
  rw [toStructure_relMap]
  exact iff_of_eq (congrArg (· = true) (atomicTable_key c ⟨⟨n, R⟩, v⟩))

theorem continuous_atomicTable : Continuous atomicTable := by
  apply continuous_pi
  intro d
  by_cases h : ∃ a, atomicKey a = d
  · obtain ⟨a, rfl⟩ := h
    simp only [atomicTable_key]
    exact continuous_eval (atom a.1.2 a.2)
  · simp only [atomicTable, Function.extend_apply' _ _ _ h]
    exact continuous_const

/-- The graph on ℕ assigned to an auxiliary structure on ℕ. -/
noncomputable def graphOfConfiguration (c : RelationalConfiguration lang ℕ) : SimpleGraph ℕ :=
  graphOfDiagram (fun d => atomicTable c d = true)

theorem continuous_graphOfConfiguration : Continuous graphOfConfiguration :=
  continuous_graphOfDiagram.comp continuous_atomicTable

theorem graphOfConfiguration_presents (c : RelationalConfiguration lang ℕ) :
    letI := c.toStructure
    Presents (graphOfConfiguration c) centerNumber (reports lang ℕ) :=
  @graphOfDiagram_presents c.toStructure _ (atomicTable_correct c)

theorem graphOfConfiguration_model_iff (c : RelationalConfiguration lang ℕ) :
    letI := HubFormulas.model (graphOfConfiguration c)
    ℕ ⊨ graphTheory ↔ c ∈ modelsOfTheory theory := by
  let := c.toStructure
  exact ((graphOfConfiguration_presents c).model_iff theory).trans mem_modelsOfTheory.symm

theorem graphOfConfiguration_iso_iff (c d : RelationalConfiguration lang ℕ) :
    Nonempty (graphOfConfiguration c ≃g graphOfConfiguration d) ↔ isoSetoid lang ℕ c d :=
  (@Presents.structure_iff _ _ _ _ _ _ _ _ lang _ c.toStructure d.toStructure
    (graphOfConfiguration_presents c) (graphOfConfiguration_presents d) _ _ _ _ _).trans
    isoSetoid_apply.symm

end VCSimpler.FO.Auxiliary
