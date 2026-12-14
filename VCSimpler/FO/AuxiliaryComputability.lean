module

public import VCSimpler.FO.AuxiliaryEffectivePresentation
public import VCSimpler.FO.TriangleEffectiveRequestsGraph
public import VCSimpler.FO.EffectiveFirstOrderCounterexample
public import VCSimpler.FO.AuxiliaryEffectiveDecision
public import VCSimpler.FO.AuxiliaryOrbitCertificatesFamily

/-! # The effective first-order counterexample

The finite schemes enumerate S. Triangle tests then enumerate an equivalent
graph theory. We use the resulting proof search for both languages and for
the effective versions of the prime model and elimination results.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language EffectiveSearch
open scoped EffectiveSearch.Graph Auxiliary.EffectiveDiagram

namespace Auxiliary

open EffectiveDiagram TriangleGraph.EffectiveRequests

theorem graphTheory_re : REPred (consequences graphTheory) :=
  re_graph_of_auxiliary (fun X _ _ => model_presentation_iff X) re_presentation

theorem graphTheory_decidable : ComputablePred (consequences graphTheory) :=
  (effective_graph_of_auxiliary (fun X _ _ => model_presentation_iff X) re_presentation).1

theorem theory_decidable : ComputablePred (consequences theory) :=
  EffectiveDecision.decidable_of_graph graphTheory_re

theorem graphTheory_effective : EffectiveGraphConclusion graphTheory :=
  graphTheory_effectiveConclusion_of_re graphTheory_re

/-- Proposition 3.4, uniformly in the arity. -/
theorem graphTheory_positive_elimination :
    ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧
      ∀ n k (φ : HubFormulas.lang.BoundedFormula (Fin n) k),
        ∃ ψ : HubFormulas.lang.BoundedFormula (Fin n) k, ψ.code = g n φ.code ∧
          TriangleGraph.IsPositive ψ ∧ ψ.IsExistential ∧ (φ ⇔[graphTheory] ψ) :=
  graphTheory_effective_positive_free graphTheory_re

theorem graphTheory_decidable_age :
    ComputablePred fun p => AgeProof.InAge (EffectiveAge.graph p) :=
  EffectiveAge.computable_of_re graphTheory_re

open PrimeEffective PrimeModel TriangleGraph

universe u

/-- Proposition 3.6, with a computable elementary diagram as well. -/
theorem graphTheory_computable_prime :
    ∃ M : NatModel graphTheory, ComputableAdjacency M.graph ∧ ElementaryDiagram M.graph ∧
      GraphCandidate M.graph ∧
      letI := HubFormulas.model M.graph
      ∀ (Y : Type u) [HubFormulas.lang.Structure Y], Y ⊨ graphTheory →
        Nonempty (ℕ ↪ₑ[HubFormulas.lang] Y) :=
  OrbitCertificates.computable_prime graphTheory_re

end Auxiliary

/-- The same complete small theory of simple graphs witnesses every clause. -/
theorem effectiveFirstOrderCounterexample :
    ∃ T : HubFormulas.lang.Theory, EffectiveGraphConclusion T :=
  ⟨Auxiliary.graphTheory, Auxiliary.graphTheory_effective⟩

end VCSimpler.FO
