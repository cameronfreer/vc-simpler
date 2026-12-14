module

public import VCSimpler.FO.TriangleEffectivePositiveFree
public import VCSimpler.FO.AuxiliaryEffectiveAge
public import VCSimpler.FO.AuxiliaryGraphPrenex

/-! # Positive elimination from a presentation of the graph axioms

The same axiom recognizer that decides membership in the age also computes
positive equivalents. Enumerating any other axiomatization with the same
models suffices for the computability theorem.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language EffectiveSearch
open scoped EffectiveSearch.Graph

namespace EffectivePositive

open Auxiliary (graphTheory)
open Auxiliary.EffectiveAge (queryCode queryCode_iff computable_queryCode)

variable (a : Nat.Partrec.Code) (ha : ∀ x, axiomCodes graphTheory x ↔ (a.eval x).Dom)

/-- Code translator with just an axiom program as computational input. -/
def fromAxioms : ℕ → ℕ := fromDecider (queryCode a ha) (queryCode_iff a ha)

theorem fromAxioms_correct : Correct graphTheory (fromAxioms a ha) :=
  fromDecider_correct (queryCode_iff a ha)

theorem computable_fromAxioms : Computable (fromAxioms a ha) :=
  computable_fromDecider (queryCode_iff a ha) (computable_queryCode a ha)

/-- Elimination on Mathlib's syntax, with the original free and bound variables. -/
def eliminateFromAxioms {n k : ℕ} (φ : Free.OpenForm n k) : Free.OpenForm n k :=
  Free.typed (fromAxioms_correct a ha) φ

theorem eliminateFromAxioms_spec {n k : ℕ} (φ : Free.OpenForm n k) :
    (eliminateFromAxioms a ha φ).code = Free.onCodes (fromAxioms a ha) n φ.code ∧
      TriangleGraph.IsPositive (eliminateFromAxioms a ha φ) ∧
      (eliminateFromAxioms a ha φ).IsExistential ∧ (φ ⇔[graphTheory] eliminateFromAxioms a ha φ) :=
  Free.typed_spec (fromAxioms_correct a ha) φ

theorem computable_eliminateFromAxioms : Computable₂ (Free.onCodes (fromAxioms a ha)) :=
  Free.computable_onCodes (computable_fromAxioms a ha)

end EffectivePositive

namespace Auxiliary

/-- Transfer the c.e. consequence set across equivalent axiomatizations. -/
theorem graphTheory_re_of_presentation {U : HubFormulas.lang.Theory}
    (same : ∀ (M : Type) [HubFormulas.lang.Structure M] [Nonempty M], M ⊨ U ↔ M ⊨ graphTheory)
    (ha : REPred (axiomCodes U)) : REPred (consequences graphTheory) := by
  apply (GraphValidity.re_consequences ha).of_eq
  intro x
  constructor
  · rintro ⟨φ, he, h⟩
    refine ⟨φ, he, Theory.models_sentence_iff.mpr fun M => ?_⟩
    have : M ⊨ U := (same M).mpr M.is_model
    exact h.realize_sentence M
  · rintro ⟨φ, he, h⟩
    refine ⟨φ, he, Theory.models_sentence_iff.mpr fun M => ?_⟩
    have : M ⊨ graphTheory := (same M).mp M.is_model
    exact h.realize_sentence M

theorem graphTheory_effective_positive_of_axioms (ha : REPred (axiomCodes graphTheory)) :
    ∃ f : ℕ → ℕ, Computable f ∧ EffectivePositive.Correct graphTheory f :=
  graphTheory_effective_positive (GraphValidity.re_consequences ha)

theorem graphTheory_effective_positive_of_prenex (ha : REPred (axiomCodes prenexGraphTheory)) :
    ∃ f : ℕ → ℕ, Computable f ∧ EffectivePositive.Correct graphTheory f :=
  graphTheory_effective_positive
    (graphTheory_re_of_presentation (fun M _ _ => prenexGraphTheory_iff M) ha)

end Auxiliary
end VCSimpler.FO
