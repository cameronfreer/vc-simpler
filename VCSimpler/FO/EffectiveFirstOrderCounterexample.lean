module

public import VCSimpler.FO.TriangleEffectivePrenex

/-! # The effective first-order counterexample from enumerable consequences

The graph language has just adjacency, with symbol code zero. Both code
predicates use the same sentence encoding and exclude malformed inputs.
The model equivalence for the enumerated axioms includes empty carriers.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language Cardinal TriangleGraph EffectiveSearch
open HubFormulas (lang model)
open scoped EffectiveSearch.Graph

/-- The conclusion of `firstOrderCounterexample` with decidability on all
natural numbers and a computably enumerable universal-existential
axiomatization of the same class of models. -/
def EffectiveGraphConclusion (T : lang.Theory) : Prop :=
  T.IsComplete ∧
  ComputablePred (consequences T) ∧
  (∀ α : Type, [Finite α] → Countable (T.CompleteType α)) ∧
  (∀ (V : Type) [M : lang.Structure V], V ⊨ T →
    Infinite V ∧ ∃ G : SimpleGraph V, model G = M ∧ G.ediam = 3) ∧
  (∀ (M N : Type) [lang.Structure M] [lang.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ T] [N ⊨ T] (f : M →[lang] N), ∃ e : M ↪ₑ[lang] N, e.toHom = f) ∧
  (∃ A : lang.Theory, REPred (axiomCodes A) ∧
    (∀ ⦃σ⦄, σ ∈ A →
      ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls) ∧
    ∀ (M : Type) [lang.Structure M], M ⊨ A ↔ M ⊨ T) ∧
  #(NatModel.Types T) = ℵ₁ ∧
  ∀ P : Set (NatModel T), Perfect P → P.Nonempty →
    ∃ G ∈ P, ∃ H ∈ P, G ≠ H ∧ Nonempty (G.graph ≃g H.graph)

/-- Use the universal-existential consequences of the constructed graph
theory as the effective axioms. All semantic properties refer to that
same graph theory, including the spectrum on the fixed carrier ℕ. -/
theorem Auxiliary.graphTheory_effectiveConclusion_of_re
    (h : REPred (consequences graphTheory)) : EffectiveGraphConclusion graphTheory :=
  ⟨graphTheory_isComplete,
    computable_codes graphTheory_isComplete h GraphValidity.prim_sentence.computablePred,
    graphTheory_small, graphTheory_diameter,
    fun _ _ _ _ _ _ _ _ f => graphTheory_modelCompleteCore f,
    ⟨EffectivePrenex.fragment graphTheory, EffectivePrenex.re_fragment h,
      fun _ hσ => hσ.1, EffectivePrenex.model_fragment_iff⟩,
    graph_spectrum⟩

/-- The effective first-order counterexample assuming only enumerability
of the consequences of the constructed graph theory. -/
theorem effectiveFirstOrderCounterexample_of_re
    (h : REPred (consequences Auxiliary.graphTheory)) :
    ∃ T : lang.Theory, EffectiveGraphConclusion T :=
  ⟨Auxiliary.graphTheory, Auxiliary.graphTheory_effectiveConclusion_of_re h⟩

end VCSimpler.FO
