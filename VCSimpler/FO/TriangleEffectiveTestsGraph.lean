module

public import VCSimpler.FO.TriangleEffectiveTestsTheory
public import VCSimpler.FO.TriangleTheory

/-! # Reduction of graph axiom enumeration to the auxiliary and T3 schemes -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open scoped Auxiliary.EffectiveDiagram
open EffectiveSearch (axiomCodes)

variable {S : Auxiliary.lang.Theory} {R : lang.Theory}

/-- The T3 presentation need only agree on graphs satisfying T1. -/
def PresentsT3 (R : lang.Theory) : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), Laws G →
    letI := model G
    V ⊨ R ↔ T3 G (Scheme.answers Auxiliary.lang G)

def compiledTheory (S : Auxiliary.lang.Theory) (R : lang.Theory) : lang.Theory :=
  simpleAxioms ∪ T1 ∪ t2Theory S ∪ R

theorem re_compiledTheory (hs : REPred (axiomCodes S)) (hr : REPred (axiomCodes R)) :
    REPred (axiomCodes (compiledTheory S R)) := by
  have h : REPred (axiomCodes (simpleAxioms ∪ T1)) :=
    ((simpleAxioms_finite.union T1_finite).image (fun σ => σ.code)).computablePred.to_re
  exact re_union (re_union h (re_t2Theory hs)) hr

theorem model_compiledTheory_iff (S : Auxiliary.lang.Theory) (hr : PresentsT3 R)
    (V : Type) [M : lang.Structure V] :
    V ⊨ compiledTheory S R ↔ V ⊨ TriangleGraph.theory S := by
  unfold compiledTheory TriangleGraph.theory
  simp only [Theory.model_union_iff]
  by_cases h : V ⊨ simpleAxioms
  · obtain ⟨G,e⟩ := exists_graph_model V h
    subst M
    rw [model_T1_iff,model_t2Theory_iff]
    by_cases l : Laws G
    · rw [hr V G l,Scheme.model_iff Auxiliary.lang G l]
    · simp [l]
  · simp [h]

theorem presentsT3_scheme : PresentsT3 (Scheme.axioms Auxiliary.lang) :=
  fun _ G l => Scheme.model_iff Auxiliary.lang G l


end VCSimpler.FO.TriangleGraph.EffectiveTests
