module

public import VCSimpler.FO.AuxiliaryEffectiveTransferMatrix

/-! # Variable blocks for the two effective S4 sentences at each level -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti Primrec
open EffectiveSearch EffectiveLegal EffectiveMaps

namespace Transfer

variable {α : Type} [Primcodable α] {n k : ℕ}

def segment (b k : ℕ) := (List.range k).map fun r => b + r

theorem primrec_segment : Primrec₂ segment :=
  to₂ (list_map (list_range.comp snd) (to₂ (nat_add.comp (fst.comp fst) snd)))

theorem slots_segment (a : Fin k → Fin n) (b : ℕ) (h : ∀ r, (a r).val = b + r.val) :
    slots a = segment b k := by
  apply List.ext_getElem
  · simp [slots,segment]
  intro r hr hs
  simp only [slots,segment,List.getElem_ofFn,List.getElem_map,List.getElem_range,
    Function.comp_apply]
  exact h ⟨r,by simpa [slots] using hr⟩

/-- Level index `i` represents the map from level `i+1` to level `i+2`.
Both output candidates are universally bound in the check. -/
def checkSize (i : ℕ) := 1 + width (i+1) + width (i+2) + width (i+2)

def checkCode (i : ℕ) :=
  checkBody (checkSize i + 1) i 0 (segment 1 (width (i+1)))
    (segment (1 + width (i+1)) (width (i+2)))
    (segment (1 + width (i+1) + width (i+2)) (width (i+2))) (checkSize i)

theorem primrec_checkSize : Primrec checkSize := by
  have w := prWidth (prSucc (prSucc Primrec.id))
  exact nat_add.comp (nat_add.comp (nat_add.comp (const 1) (prWidth succ)) w) w

theorem primrec_checkCode : Primrec checkCode := by
  have a := nat_add.comp (const 1) (prWidth succ)
  have w := prWidth (prSucc (prSucc Primrec.id))
  exact primrec_checkBody (prSucc primrec_checkSize) Primrec.id (const 0)
    (primrec_segment.comp (const 1) (prWidth succ)) (primrec_segment.comp a w)
    (primrec_segment.comp (nat_add.comp a w) w) primrec_checkSize

section Check

variable (i : ℕ)

def checkZ : Fin (checkSize i + 1) :=
  Fin.castAdd 1 (Fin.castAdd (width (i+2)) (Fin.castAdd (width (i+2))
    (Fin.castAdd (width (i+1)) (0 : Fin 1))))

def checkA (r : Fin (width (i+1))) : Fin (checkSize i + 1) :=
  Fin.castAdd 1 (Fin.castAdd (width (i+2)) (Fin.castAdd (width (i+2)) (Fin.natAdd 1 r)))

def checkY (r : Fin (width (i+2))) : Fin (checkSize i + 1) :=
  Fin.castAdd 1 (Fin.castAdd (width (i+2)) (Fin.natAdd (1 + width (i+1)) r))

def checkY' (r : Fin (width (i+2))) : Fin (checkSize i + 1) :=
  Fin.castAdd 1 (Fin.natAdd (1 + width (i+1) + width (i+2)) r)

def checkT : Fin (checkSize i + 1) := Fin.natAdd (checkSize i) (0 : Fin 1)

def checkSem : Sem (checkSize i + 1) :=
  fun _ _ v => MapClause.Check (i+1) (v (checkZ i)) (fun r => v (checkA i r))
    (fun r => v (checkY i r)) (fun r => v (checkY' i r)) (v (checkT i))

theorem codes_check : Codes (checkSize i + 1) (checkCode i) (checkSem i) := by
  have h := codes_checkBody (checkZ i) (checkA i) (checkY i) (checkY' i) (checkT i)
  rw [slots_segment (checkA i) 1 (fun _ => rfl),
    slots_segment (checkY i) (1 + width (i+1)) (fun _ => rfl),
    slots_segment (checkY' i) (1 + width (i+1) + width (i+2)) (fun _ => rfl)] at h
  exact h

end Check

/-- Supply universally binds the node, source list and threshold. All slots
of the target list are existential witnesses. -/
def supplySize (i : ℕ) := 1 + width (i+1) + 1
def outputSize (i : ℕ) := width (i+2)

def supplyCode (i : ℕ) :=
  supplyBody (supplySize i + outputSize i) i 0 (segment 1 (width (i+1)))
    (1 + width (i+1)) (segment (supplySize i) (outputSize i))

theorem primrec_supplySize : Primrec supplySize :=
  prSucc (nat_add.comp (const 1) (prWidth succ))

theorem primrec_outputSize : Primrec outputSize := prWidth (prSucc (prSucc Primrec.id))

theorem primrec_supplyCode : Primrec supplyCode :=
  primrec_supplyBody (nat_add.comp primrec_supplySize primrec_outputSize) Primrec.id (const 0)
    (primrec_segment.comp (const 1) (prWidth succ)) (nat_add.comp (const 1) (prWidth succ))
    (primrec_segment.comp primrec_supplySize primrec_outputSize)

section Supply

variable (i : ℕ)

def supplyZ : Fin (supplySize i + outputSize i) :=
  Fin.castAdd (outputSize i) (Fin.castAdd 1 (Fin.castAdd (width (i+1)) (0 : Fin 1)))

def supplyA (r : Fin (width (i+1))) : Fin (supplySize i + outputSize i) :=
  Fin.castAdd (outputSize i) (Fin.castAdd 1 (Fin.natAdd 1 r))

def supplyT : Fin (supplySize i + outputSize i) :=
  Fin.castAdd (outputSize i) (Fin.natAdd (1 + width (i+1)) (0 : Fin 1))

def supplyY (r : Fin (width (i+2))) : Fin (supplySize i + outputSize i) :=
  Fin.natAdd (supplySize i) r

def supplySem : Sem (supplySize i + outputSize i) :=
  fun _ _ v => MapClause.Active (i+1) (v (supplyZ i)) (fun r => v (supplyA i r)) (v (supplyT i)) →
    transfer (i+1) (v (supplyZ i)) (fun r => v (supplyA i r)) (fun r => v (supplyY i r))

theorem codes_supply : Codes (supplySize i + outputSize i) (supplyCode i) (supplySem i) := by
  have h := codes_supplyBody (supplyZ i) (supplyA i) (supplyT i) (supplyY i)
  rw [slots_segment (supplyA i) 1 (fun _ => rfl),
    slots_segment (supplyY i) (supplySize i) (fun _ => rfl)] at h
  exact h

end Supply

end Transfer

end VCSimpler.FO.Auxiliary.EffectiveDiagram
