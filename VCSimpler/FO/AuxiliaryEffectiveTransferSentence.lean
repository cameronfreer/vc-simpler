module

public import VCSimpler.FO.AuxiliaryEffectiveTransferSyntax

/-! # Direct syntax for the global S4 check and supply sentences -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti Primrec
open EffectiveSearch EffectiveLegal EffectiveMaps

namespace Transfer

variable {n i : ℕ}

def ordersForm (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y : Fin (width (i+2)) → Fin n) : Form n :=
  allOrders (width (i+1)) fun p => allOrders (width (i+2)) fun q =>
    transferForm z (reorder a p) (reorder y q)

theorem code_ordersForm (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y : Fin (width (i+2)) → Fin n) :
    (ordersForm z a y).code = ordersCode n i z (slots a) (slots y) := by
  unfold ordersForm ordersCode
  refine code_allOrders _ _ _ fun σ => code_allOrders _ _ _ fun τ => ?_
  rw [reorder_perm,reorder_perm,code_transferForm,permute_slots,permute_slots]

def uniqueForm (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y y' : Fin (width (i+2)) → Fin n) : Form n :=
  transferForm z a y' ⟹ anyOrder (width (i+2)) fun q => sameForm y' (reorder y q)

theorem code_uniqueForm (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y y' : Fin (width (i+2)) → Fin n) :
    (uniqueForm z a y y').code = uniqueCode n i z (slots a) (slots y) (slots y') := by
  rw [uniqueForm,BoundedFormula.code_imp,code_transferForm,uniqueCode]
  refine congrArg _ (code_anyOrder _ _ _ fun τ => ?_)
  rw [reorder_perm,code_sameForm,permute_slots]

def typedForm (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y : Fin (width (i+2)) → Fin n) (t : Fin n) : Form n :=
  unaryForm (SortTag.nodes (i+1)).symbol z ⊓ (unaryForm (thresholdSymbol 1) t ⊓
    (listedForm a t ⊓ (constantForm y z ⊔ listedForm y t)))

theorem code_typedForm (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y : Fin (width (i+2)) → Fin n) (t : Fin n) :
    (typedForm z a y t).code = typedCode n i z (slots a) (slots y) t := by
  simp only [typedForm,BoundedFormula.code_inf,BoundedFormula.code_sup,
    code_unaryForm,code_listedForm,code_constantForm]
  rfl

def checkForm (i : ℕ) : Form (checkSize i + 1) :=
  transferForm (checkZ i) (checkA i) (checkY i) ⟹
    (typedForm (checkZ i) (checkA i) (checkY i) (checkT i) ⊓
      (ordersForm (checkZ i) (checkA i) (checkY i) ⊓
        uniqueForm (checkZ i) (checkA i) (checkY i) (checkY' i)))

theorem code_checkForm (i : ℕ) : (checkForm i).code = checkCode i := by
  simp only [checkForm,BoundedFormula.code_imp,BoundedFormula.code_inf,code_transferForm,
    code_typedForm,code_ordersForm,code_uniqueForm,
    slots_segment (checkA i) 1 (fun _ => rfl),
    slots_segment (checkY i) (1 + width (i+1)) (fun _ => rfl),
    slots_segment (checkY' i) (1 + width (i+1) + width (i+2)) (fun _ => rfl)]
  rfl

def supplyForm (i : ℕ) : Form (supplySize i + outputSize i) :=
  (unaryForm (SortTag.nodes (i+1)).symbol (supplyZ i) ⊓
    (unaryForm (thresholdSymbol 1) (supplyT i) ⊓ edgeForm (supplyA i) (supplyT i))) ⟹
    transferForm (supplyZ i) (supplyA i) (supplyY i)

theorem code_supplyForm (i : ℕ) : (supplyForm i).code = supplyCode i := by
  simp only [supplyForm,BoundedFormula.code_imp,BoundedFormula.code_inf,code_unaryForm,
    code_edgeForm,code_transferForm,slots_segment (supplyA i) 1 (fun _ => rfl),
    slots_segment (supplyY i) (supplySize i) (fun _ => rfl)]
  rfl

def checkSentence (i : ℕ) : lang.Sentence := (bindLast (checkSize i) 1 (checkForm i)).alls

def supplySentence (i : ℕ) : lang.Sentence :=
  (bindLast (supplySize i) (outputSize i) (supplyForm i)).alls

theorem code_checkSentence (i : ℕ) : (checkSentence i).code = checkClosed i := by
  rw [checkSentence,code_alls,code_bindLast,code_checkForm]
  rfl

theorem code_supplySentence (i : ℕ) : (supplySentence i).code = supplyClosed i := by
  rw [supplySentence,code_alls,code_bindLast,code_supplyForm]
  rfl

theorem realize_checkSentence (M : Type) [lang.Structure M] (i : ℕ) :
    M ⊨ checkSentence i ↔ M ⊨ MapClause.check (i+1) := by
  obtain ⟨ψ,_,he,ok⟩ := (codes_check i).close
  rw [BoundedFormula.code_injective ((code_checkSentence i).trans he.symm), ok]
  exact check_iff i

theorem realize_supplySentence (M : Type) [lang.Structure M] (i : ℕ) :
    M ⊨ supplySentence i ↔ M ⊨ MapClause.supply (i+1) := by
  obtain ⟨ψ,_,he,ok⟩ := (codes_supply i).close
  rw [BoundedFormula.code_injective ((code_supplySentence i).trans he.symm), ok]
  exact supply_iff i

end Transfer

end VCSimpler.FO.Auxiliary.EffectiveDiagram
