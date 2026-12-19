module

public import VCSimpler.FO.AuxiliaryDecidablePresentation
public import VCSimpler.FO.TriangleDecidableLiterals
public import VCSimpler.FO.TriangleDecidableTranslationSearch
public import VCSimpler.FO.TriangleEffectiveRequestsGraph
import TauCeti.Computability.Primrec.FiniteSet

/-! # Primitive recursive membership in the graph presentation -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas
open scoped EffectiveSearch.Graph Auxiliary.EffectiveDiagram
open EffectiveSearch (axiomCodes)

variable {S : Auxiliary.lang.Theory}

namespace EffectiveTests

private theorem primrec_union {U W : lang.Theory} (hu : PrimrecPred (axiomCodes U))
    (hw : PrimrecPred (axiomCodes W)) : PrimrecPred (axiomCodes (U ∪ W)) := by
  apply (hu.or hw).of_eq
  intro x
  simp only [axiomCodes,Set.mem_union,or_and_right,exists_or]

theorem primrec_t2Theory (h : PrimrecPred (axiomCodes S)) :
    PrimrecPred (axiomCodes (t2Theory S)) :=
  primrec_union primrec_exclusiveTheory (primrec_translated h)

theorem primrec_compiledTheory {R : lang.Theory} (hs : PrimrecPred (axiomCodes S))
    (hr : PrimrecPred (axiomCodes R)) : PrimrecPred (axiomCodes (compiledTheory S R)) := by
  have h : PrimrecPred (axiomCodes (simpleAxioms ∪ T1)) :=
    ((simpleAxioms_finite.union T1_finite).image (fun σ => σ.code)).primrecPred
  exact primrec_union (primrec_union h (primrec_t2Theory hs)) hr

end EffectiveTests

namespace EffectiveRequests

theorem primrec_graphPresentation (h : PrimrecPred (axiomCodes S)) :
    PrimrecPred (axiomCodes (graphPresentation S)) :=
  EffectiveTests.primrec_compiledTheory h primrec_t3Theory

/-- The exact presentation using the auxiliary S1 through S5 schemes. -/
theorem primrec_graphPresentation_presentation :
    PrimrecPred (axiomCodes (graphPresentation Auxiliary.EffectiveDiagram.presentation)) :=
  primrec_graphPresentation Auxiliary.EffectiveDiagram.primrec_presentation

/-- On every carrier the recognized list axiomatizes the graph theory T. -/
theorem model_graphPresentation_presentation_iff (V : Type) [M : lang.Structure V] :
    V ⊨ graphPresentation Auxiliary.EffectiveDiagram.presentation ↔ V ⊨ Auxiliary.graphTheory := by
  rw [model_graphPresentation_iff, Auxiliary.graphTheory]
  by_cases h : V ⊨ simpleAxioms
  · obtain ⟨G,e⟩ := exists_graph_model V h
    subst M
    rw [TriangleGraph.model_iff, TriangleGraph.model_iff]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    let := T2.decode Auxiliary.lang G
    rw [EffectiveTests.model_t2_decode_iff, EffectiveTests.model_t2_decode_iff,
      Auxiliary.EffectiveDiagram.model_presentation_iff]
  · simp [TriangleGraph.theory, Theory.model_union_iff, h]

end EffectiveRequests

end VCSimpler.FO.TriangleGraph
