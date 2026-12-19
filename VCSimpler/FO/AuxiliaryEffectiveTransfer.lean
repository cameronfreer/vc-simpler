module

public import VCSimpler.FO.AuxiliaryEffectiveTransferSentence

/-! # An effective universal-existential presentation of the basic S4 map laws -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language
open Transfer


/-- Even indices check a recorded tuple. Odd indices supply an output.
The formula is constructed before numerical encoding. -/
def transferSentence (j : ℕ) : lang.Sentence :=
  if j % 2 = 0 then checkSentence (j / 2) else supplySentence (j / 2)

theorem code_transferSentence (j : ℕ) :
    (transferSentence j).code = transferAxiomCode j := by
  unfold transferSentence transferAxiomCode
  split
  · exact code_checkSentence _
  · exact code_supplySentence _

theorem primrec_transferSentence : Primrec fun j => (transferSentence j).code :=
  primrec_transferAxiomCode.of_eq fun j => (code_transferSentence j).symm

theorem range_transferSentence : Set.range transferSentence = transferTheory := by
  ext σ
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨τ,hτ,he⟩ := (range_transferAxiomCode _).mp ⟨j,rfl⟩
    exact BoundedFormula.code_injective (he.trans (code_transferSentence j).symm) ▸ hτ
  · intro h
    obtain ⟨j,hj⟩ := (range_transferAxiomCode _).mpr ⟨σ,h,rfl⟩
    exact ⟨j,BoundedFormula.code_injective ((code_transferSentence j).trans hj)⟩

theorem transferSentence_forall_exists (j : ℕ) :
    ∃ k, ∃ φ : Form k, φ.IsExistential ∧ transferSentence j = φ.alls :=
  transferTheory_forall_exists (range_transferSentence ▸ Set.mem_range_self j)

theorem model_transfer_iff (M : Type) [lang.Structure M] :
    M ⊨ (Set.range transferSentence : lang.Theory) ↔ ∀ (n : ℕ) [NeZero n], MapLaws n M := by
  rw [range_transferSentence,model_transferTheory_iff]

theorem model_transfer_iff_original (M : Type) [lang.Structure M] :
    M ⊨ (Set.range transferSentence : lang.Theory) ↔ M ⊨ mapTheory := by
  rw [range_transferSentence,model_transferTheory_iff_original]

end VCSimpler.FO.Auxiliary.EffectiveDiagram
