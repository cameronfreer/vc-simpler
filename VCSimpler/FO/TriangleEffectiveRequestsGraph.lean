module

public import VCSimpler.FO.TriangleEffectiveRequestsTheory
public import VCSimpler.FO.TriangleEffectiveTestsReduction
public import VCSimpler.FO.TriangleEffectivePrenex

/-! # The graph presentation with all T3 hypotheses discharged -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveRequests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open EffectiveTests
open EffectiveSearch (axiomCodes)
open scoped Auxiliary.EffectiveDiagram
open EffectiveSearch (consequences)

variable {S : Auxiliary.lang.Theory}

/-- T1, the paired T2 translation of S, and the masked T3 scheme. -/
def graphPresentation (S : Auxiliary.lang.Theory) := compiledTheory S t3Theory

theorem re_graphPresentation (h : REPred (axiomCodes S)) :
    REPred (axiomCodes (graphPresentation S)) :=
  re_compiledTheory h re_t3Theory

theorem model_graphPresentation_iff (S : Auxiliary.lang.Theory)
    (V : Type) [lang.Structure V] :
    V ⊨ graphPresentation S ↔ V ⊨ TriangleGraph.theory S :=
  model_compiledTheory_iff S presentsT3 V

/-- Any enumerable presentation of S on nonempty structures suffices. -/
theorem re_graph_of_auxiliary
    (same : ∀ (X : Type) [Auxiliary.lang.Structure X] [Nonempty X],
      X ⊨ S ↔ X ⊨ Auxiliary.theory)
    (h : REPred (axiomCodes S)) : REPred (consequences Auxiliary.graphTheory) :=
  re_graph_consequences same presentsT3 h re_t3Theory

/-- The universal-existential presentation is obtained by enumerating
consequences of the required shape. -/
theorem effective_graph_of_auxiliary
    (same : ∀ (X : Type) [Auxiliary.lang.Structure X] [Nonempty X],
      X ⊨ S ↔ X ⊨ Auxiliary.theory)
    (h : REPred (axiomCodes S)) :
    ComputablePred (consequences Auxiliary.graphTheory) ∧
      ∃ A : lang.Theory, REPred (axiomCodes A) ∧
        (∀ ⦃σ⦄, σ ∈ A → EffectivePrenex.Shape σ) ∧
        ∀ (M : Type) [lang.Structure M], M ⊨ A ↔ M ⊨ Auxiliary.graphTheory :=
  EffectivePrenex.effective_of_presentation
    (fun M _ _ => model_graph_iff same presentsT3 M) (re_graphPresentation h)


end VCSimpler.FO.TriangleGraph.EffectiveRequests
