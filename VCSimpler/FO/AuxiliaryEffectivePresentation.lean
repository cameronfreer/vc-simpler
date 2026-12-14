module

public import VCSimpler.FO.AuxiliaryEffectiveTransferEnumeration
public import VCSimpler.FO.AuxiliaryEffectiveTransport
public import VCSimpler.FO.AuxiliaryEffectivePermittedSentence
public import VCSimpler.FO.AuxiliaryEffectiveMapsEnumeration

/-! # A single effective presentation of S1 through S5 -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language EffectiveSearch TauCeti

/-- Use the finite rejection test for S3, the two map clauses and the
transport conditions for S4, and full finite diagram requests for S5. -/
def presentation : lang.Theory :=
  orderTheory ∪ nodeTheory ∪ markTheory ∪ weightTheory ∪ s3Theory ∪
    transferTheory ∪ transportTheory ∪ scheme MapBlockLaws

def presentationFamily : AxiomFamily presentation :=
  ((s123Family.union transferFamily).union transportFamily).union EffectiveMaps.s5Family

theorem re_presentation : REPred (axiomCodes presentation) := presentationFamily.re

theorem model_presentation_iff (M : Type) [lang.Structure M] :
    M ⊨ presentation ↔ M ⊨ theory := by
  simp only [presentation, theory, localTheory, Theory.model_union_iff,
    model_scheme_iff, model_s3Theory_iff_original, model_transferTheory_iff_original,
    model_transport_iff, and_assoc]

theorem presentation_forall_exists {σ : lang.Sentence} (h : σ ∈ presentation) :
    ∃ k, ∃ ψ : Form k, ψ.IsExistential ∧ σ = ψ.alls := by
  rcases h with ((((h|h)|h)|h)|h)
  · exact localTheory_forall_exists (.inl (.inl (.inl h)))
  · exact s3Theory_forall_exists h
  · exact transferTheory_forall_exists h
  · exact transportTheory_forall_exists h
  · exact compiledTheory_forall_exists (.inr h)

/-- Even an empty batch can emit the sort axiom. -/
def presentationCode := presentationFamily.enumerate OrderClause.typed.sentence.code

theorem primrec_presentationCode : Primrec presentationCode :=
  presentationFamily.primrec_enumerate _

theorem range_presentationCode (x : ℕ) :
    x ∈ Set.range presentationCode ↔ axiomCodes presentation x :=
  presentationFamily.range_enumerate
    ⟨_,.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨OrderClause.typed,rfl⟩)))))),rfl⟩ x

end VCSimpler.FO.Auxiliary.EffectiveDiagram
