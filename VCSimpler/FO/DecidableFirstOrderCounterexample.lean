module

public import VCSimpler.FO.TriangleDecidablePrenex
public import VCSimpler.FO.AuxiliaryComputability

/-! # The first-order counterexample with the decidable universal-existential fragment -/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language Cardinal TriangleGraph EffectiveSearch
open HubFormulas (lang model)
open scoped EffectiveSearch.Graph

/-- Decide membership in the set of *all* universal-existential consequences. -/
theorem Auxiliary.graphTheory_decidable_fragment :
    ComputablePred (axiomCodes (EffectivePrenex.fragment graphTheory)) :=
  EffectivePrenex.computable_fragment graphTheory_decidable

/-- Both the consequences and the universal-existential axioms are decidable
on all natural numbers under the same graph sentence coding. -/
theorem decidableFirstOrderCounterexample :
    ∃ T : lang.Theory,
    T.IsComplete ∧
    ComputablePred (consequences T) ∧
    (∀ α : Type, [Finite α] → Countable (T.CompleteType α)) ∧
    (∀ (V : Type) [M : lang.Structure V], V ⊨ T →
      Infinite V ∧ ∃ G : SimpleGraph V, model G = M ∧ G.ediam = 3) ∧
    (∀ (M N : Type) [lang.Structure M] [lang.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T] (f : M →[lang] N), ∃ e : M ↪ₑ[lang] N, e.toHom = f) ∧
    (∃ A : lang.Theory, ComputablePred (axiomCodes A) ∧
      (∀ ⦃σ⦄, σ ∈ A →
        ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls) ∧
      ∀ (M : Type) [lang.Structure M], M ⊨ A ↔ M ⊨ T) ∧
    #(NatModel.Types T) = ℵ₁ ∧
    ∀ P : Set (NatModel T), Perfect P → P.Nonempty →
      ∃ G ∈ P, ∃ H ∈ P, G ≠ H ∧ Nonempty (G.graph ≃g H.graph) := by
  obtain ⟨hc, hd, hs, hg, hcore, _, hspec⟩ := Auxiliary.graphTheory_effective
  exact ⟨Auxiliary.graphTheory, hc, hd, hs, hg, hcore,
    ⟨_, Auxiliary.graphTheory_decidable_fragment, fun _ h => h.1, EffectivePrenex.model_fragment_iff⟩,
    hspec⟩

end VCSimpler.FO
