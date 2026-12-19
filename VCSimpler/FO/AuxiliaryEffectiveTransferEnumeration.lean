module

public import VCSimpler.FO.AuxiliaryEffectiveTransferSemantics

/-! # Primitive recursive enumeration of both S4 transfer clauses -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti Primrec
open EffectiveSearch EffectiveLegal EffectiveMaps

namespace Transfer

def checkClosed (i : ℕ) := closureCode (checkSize i) 1 (checkCode i)
def supplyClosed (i : ℕ) := closureCode (supplySize i) (outputSize i) (supplyCode i)

theorem primrec_checkClosed : Primrec checkClosed :=
  primrec_closureCode primrec_checkSize (const 1) primrec_checkCode

theorem primrec_supplyClosed : Primrec supplyClosed :=
  primrec_closureCode primrec_supplySize primrec_outputSize primrec_supplyCode

theorem checkClosed_spec (i : ℕ) : axiomCodes checkTheory (checkClosed i) := by
  obtain ⟨ψ,_,code,_⟩ := (codes_check i).close
  exact ⟨_,⟨i,Set.mem_univ _,code.symm⟩,code⟩

theorem supplyClosed_spec (i : ℕ) : axiomCodes supplyTheory (supplyClosed i) := by
  obtain ⟨ψ,_,code,_⟩ := (codes_supply i).close
  exact ⟨_,⟨i,Set.mem_univ _,code.symm⟩,code⟩

end Transfer

open Transfer

/-- Stage `i` gives one check and one supply axiom for mathematical level `i+1`. -/
def transferFamily : AxiomFamily transferTheory where
  codes i := [checkClosed i, supplyClosed i]
  primrec := list_cons.comp primrec_checkClosed (list_cons.comp primrec_supplyClosed (const []))
  spec x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨σ,(⟨i,_,h⟩|⟨i,_,h⟩),rfl⟩
      · exact ⟨i,.inl h.symm⟩
      · exact ⟨i,.inr h.symm⟩
    · rintro ⟨i,rfl|rfl⟩
      · obtain ⟨σ,hs,eq⟩ := checkClosed_spec i
        exact ⟨σ,.inl hs,eq⟩
      · obtain ⟨σ,hs,eq⟩ := supplyClosed_spec i
        exact ⟨σ,.inr hs,eq⟩

theorem re_transferTheory : REPred (axiomCodes transferTheory) := transferFamily.re

def transferAxiomCode (j : ℕ) :=
  if j % 2 = 0 then checkClosed (j / 2) else supplyClosed (j / 2)

theorem primrec_transferAxiomCode : Primrec transferAxiomCode := by
  have half := nat_div.comp Primrec.id (const 2)
  exact Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.id (const 2)) (const 0))
    (primrec_checkClosed.comp half) (primrec_supplyClosed.comp half)

theorem range_transferAxiomCode (x : ℕ) :
    x ∈ Set.range transferAxiomCode ↔ axiomCodes transferTheory x := by
  rw [transferFamily.spec]
  change _ ↔ ∃ i, x ∈ [checkClosed i,supplyClosed i]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨j / 2,?_⟩
    unfold transferAxiomCode
    split <;> simp
  · rintro ⟨i,rfl|rfl⟩
    · exact ⟨2*i,by rw [transferAxiomCode, ite_eq_left (by omega), show 2*i / 2 = i by omega]⟩
    · exact ⟨2*i+1,by rw [transferAxiomCode, ite_eq_right (by omega),
        show (2*i+1) / 2 = i by omega]⟩

end VCSimpler.FO.Auxiliary.EffectiveDiagram
