module

public import VCSimpler.FO.AuxiliaryDecidableDiagrams
public import VCSimpler.FO.AuxiliaryDecidableLocal
public import Mathlib.ModelTheory.Satisfiability

/-! # A decidable universal-existential axiomatization of S

The test recognizes exactly the codes of the existing S1 through S5
presentation. Its bounds come from the symbols and binders of the input.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language EffectiveSearch

namespace EffectiveDiagram

open Recognition

/-- Decide axiom membership, including rejection of all malformed codes. -/
theorem primrec_presentation : PrimrecPred (axiomCodes presentation) := by
  have s1 := Recognition.union (Recognition.union primrec_orderTheory primrec_nodeTheory)
    primrec_markTheory
  have s123 := Recognition.union (Recognition.union s1 primrec_weightTheory) primrec_s3Theory
  exact Recognition.union
    (Recognition.union (Recognition.union s123 primrec_transferTheory) primrec_transportTheory)
    primrec_s5Theory

theorem computable_presentation : ComputablePred (axiomCodes presentation) :=
  primrec_presentation.computablePred

theorem primrec_range_presentationCode : PrimrecPred (· ∈ Set.range presentationCode) :=
  primrec_presentation.of_eq fun x => (range_presentationCode x).symm

/-- Transfer the model equivalence from small structures to any universe.
Both theories impose the order axioms, so neither admits an empty carrier. -/
theorem model_presentation_iff_univ (M : Type*) [lang.Structure M] :
    M ⊨ presentation ↔ M ⊨ theory := by
  have transfer {U W : lang.Theory} (sub : orderTheory ⊆ U)
      (small : ∀ (N : Type) [lang.Structure N], N ⊨ U → N ⊨ W) (h : M ⊨ U) :
      M ⊨ W := by
    have : Infinite M := infinite_of_model (h.mono sub)
    let := Infinite.nonempty M
    refine W.model_iff.mpr fun σ hσ => ?_
    have hs : U ⊨ᵇ σ := Theory.models_sentence_iff.mpr fun N =>
      W.model_iff.mp (small N N.is_model) σ hσ
    exact hs.realize_sentence M
  exact ⟨transfer (by intro σ hσ; simp [presentation, hσ])
      (fun N _ => (model_presentation_iff N).mp),
    transfer (order_subset_local.trans local_subset) (fun N _ => (model_presentation_iff N).mpr)⟩

end EffectiveDiagram

open scoped EffectiveDiagram

/-- The auxiliary theory has a decidable set of universal-existential axioms
in the original language, equivalent on every structure. -/
theorem theory_decidable_axiomatization :
    ∃ A : lang.Theory, ComputablePred (axiomCodes A) ∧
      (∀ ⦃σ⦄, σ ∈ A → ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls) ∧
      ∀ (M : Type*) [lang.Structure M], M ⊨ A ↔ M ⊨ theory :=
  ⟨EffectiveDiagram.presentation, EffectiveDiagram.computable_presentation,
    fun _ h => EffectiveDiagram.presentation_forall_exists h,
    EffectiveDiagram.model_presentation_iff_univ⟩

end VCSimpler.FO.Auxiliary
