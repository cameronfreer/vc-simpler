module

public import VCSimpler.FO.AuxiliaryEffectivePermittedSyntax

/-! # An enumeration by actual universal S3 sentences -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch EffectiveLegal

namespace Exclusion

variable (test : Sample → Prop) [DecidablePred test]

def select (fallback : Input) (i : ℕ) : Input :=
  let p := proposal i.unpair.1
  if i.unpair.2 = 0 ∧ p.2.2.Sublist (atoms p.1 p.2.1) ∧ ¬test (sample p)
    then p else fallback

theorem code_select (ht : PrimrecPred test) (fallback : Input) (i : ℕ) :
    code (select test fallback i) = (family test ht).enumerate (code fallback) i := by
  change _ = (batch test i.unpair.1).getD i.unpair.2 (code fallback)
  rw [select,batch]
  have eq (p : Input) : p.2.2.Sublist (atoms p.1 p.2.1) ∧ ¬test (sample p) ↔
      rejected test p := and_congr List.mem_sublists'.symm Iff.rfl
  dsimp only
  by_cases h : rejected test (proposal i.unpair.1)
  · rw [ite_eq_left h]
    cases i.unpair.2
    · rw [ite_eq_left (And.intro rfl ((eq _).mpr h))]
      rfl
    · rw [ite_eq_right (fun h => Nat.succ_ne_zero _ h.1)]
      rfl
  · rw [ite_eq_right h,ite_eq_right (fun a => h ((eq _).mp a.2))]
    simp

end Exclusion

/-- The same codes as the batch enumerator, constructed as formulas
without evaluating any formula code. -/
def s3Sentence (i : ℕ) : lang.Sentence :=
  Exclusion.sentence (@Exclusion.select checkS3 decideS3 badRow i)

theorem code_s3Sentence (i : ℕ) : (s3Sentence i).code = s3Code i := by
  rw [s3Sentence,Exclusion.code_sentence]
  exact @Exclusion.code_select checkS3 decideS3 primrec_checkS3 badRow i

theorem primrec_s3Sentence : Primrec fun i => (s3Sentence i).code :=
  primrec_s3Code.of_eq fun i => (code_s3Sentence i).symm

theorem range_s3Sentence : Set.range s3Sentence = s3Theory := by
  ext σ
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨τ,hτ,he⟩ := (range_s3Code _).mp ⟨i,rfl⟩
    exact BoundedFormula.code_injective (he.trans (code_s3Sentence i).symm) ▸ hτ
  · intro h
    obtain ⟨i,hi⟩ := (range_s3Code _).mpr ⟨σ,h,rfl⟩
    exact ⟨i,BoundedFormula.code_injective ((code_s3Sentence i).trans hi)⟩

theorem s3Sentence_universal (i : ℕ) :
    ∃ k, ∃ φ : Form k, φ.IsQF ∧ s3Sentence i = φ.alls :=
  s3Theory_universal (range_s3Sentence ▸ Set.mem_range_self i)

theorem s3Sentence_forall_exists (i : ℕ) :
    ∃ k, ∃ φ : Form k, φ.IsExistential ∧ s3Sentence i = φ.alls :=
  s3Theory_forall_exists (range_s3Sentence ▸ Set.mem_range_self i)

theorem model_s3_iff (M : Type) [lang.Structure M] :
    M ⊨ (Set.range s3Sentence : lang.Theory) ↔ RowTyping M ∧ TableLaws admitted M := by
  rw [range_s3Sentence,model_s3Theory_iff]

theorem model_s123_iff (M : Type) [lang.Structure M] :
    M ⊨ (Set.range s12Sentence ∪ Set.range s3Sentence : lang.Theory) ↔
      OrderLaws M ∧ NodeLaws M ∧ MarkLaws M ∧ WeightLaws M ∧
      RowTyping M ∧ TableLaws admitted M := by
  simp only [Theory.model_union_iff,model_s12_iff,model_s3_iff,and_assoc]

end VCSimpler.FO.Auxiliary.EffectiveDiagram
