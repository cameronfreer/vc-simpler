module

public import VCSimpler.FO.AuxiliarySpectrum
public import VCSimpler.FO.AuxiliaryPositive
public import VCSimpler.FO.AuxiliarySmall
public import VCSimpler.FO.AuxiliaryConsistency
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-! # A first-order counterexample in the language of graphs

The language has a single binary relation symbol. The topology on
`NatModel T` is the one given by the adjacency coordinates
(`NatModel.continuous_iff_adj`).
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language Cardinal TriangleGraph
open HubFormulas (lang model)

/-- Every model is an infinite simple graph of diameter exactly three. -/
theorem Auxiliary.graphTheory_diameter (V : Type) [M : HubFormulas.lang.Structure V]
    (h : V ⊨ graphTheory) :
    Infinite V ∧ ∃ G : SimpleGraph V, model G = M ∧ G.ediam = 3 := by
  obtain ⟨G,eq,_⟩ := TriangleGraph.models_are_graphs theory V h
  subst M
  have sub := order_subset_local.trans local_subset
  let := infinite_centers sub G h
  obtain ⟨upper,x,y,_,_,_,d⟩ := graph_diameter_three sub G h
  refine ⟨Infinite.of_injective (@Subtype.val V (Owner G)) Subtype.val_injective, G, rfl,
    le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v => ?_) ?_⟩
  · obtain ⟨w,_,hw⟩ := upper u v
    exact w.edist_le.trans (by exact_mod_cast hw)
  · rw [← d]
    exact SimpleGraph.edist_le_ediam

open Auxiliary (graphTheory graphTheory_isComplete graphTheory_small graphTheory_diameter
  graphTheory_modelCompleteCore graphTheory_has_forall_exists graph_spectrum) in
/-- The semantic assertions of the first-order counterexample, including
the existence of an equivalent universal-existential axiomatization.
Here the maps in the elementary embedding conclusion are arbitrary
homomorphisms. -/
theorem firstOrderCounterexample :
    ∃ T : lang.Theory,
      T.IsComplete ∧
      (∀ α : Type, [Finite α] → Countable (T.CompleteType α)) ∧
      (∀ (V : Type) [M : lang.Structure V], V ⊨ T →
        Infinite V ∧ ∃ G : SimpleGraph V, model G = M ∧ G.ediam = 3) ∧
      (∀ (M N : Type) [lang.Structure M] [lang.Structure N] [Nonempty M] [Nonempty N]
        [M ⊨ T] [N ⊨ T] (f : M →[lang] N), ∃ e : M ↪ₑ[lang] N, e.toHom = f) ∧
      (∃ A : lang.Theory,
        (∀ ⦃σ⦄, σ ∈ A →
          ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls) ∧
        ∀ (M : Type) [lang.Structure M], M ⊨ A ↔ M ⊨ T) ∧
      #(NatModel.Types T) = ℵ₁ ∧
      ∀ P : Set (NatModel T), Perfect P → P.Nonempty →
        ∃ G ∈ P, ∃ H ∈ P, G ≠ H ∧ Nonempty (G.graph ≃g H.graph) :=
  ⟨graphTheory, graphTheory_isComplete, graphTheory_small, graphTheory_diameter,
    fun _ _ _ _ _ _ _ _ f => graphTheory_modelCompleteCore f,
    graphTheory_has_forall_exists, graph_spectrum⟩

end VCSimpler.FO
