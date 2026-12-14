module

public import VCSimpler.FO.AuxiliaryEffectiveTransferEnumeration
public import VCSimpler.FO.AuxiliaryEffectivePermittedSyntax

/-! # Constructing the S4 matrices directly as bounded formulas -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti Primrec
open EffectiveSearch EffectiveLegal EffectiveMaps

namespace Transfer

open Exclusion (conjunction code_conjunction sign code_sign)

variable {n k i : ℕ}

def allFin (f : Fin k → Form n) : Form n := conjunction n (List.ofFn f)

theorem code_allFin (f : Fin k → Form n) (g : ℕ → ℕ)
    (h : ∀ j, (f j).code = g j.val) :
    (allFin f).code = collect n (List.range k) g := by
  rw [allFin,code_conjunction,collect,List.map_ofFn]
  apply congrArg (conjoin n)
  apply List.ext_getElem
  · simp
  intro r hr hs
  simp only [List.getElem_ofFn,Function.comp_apply,List.getElem_map,List.getElem_range]
  exact h ⟨r,by simpa using hr⟩

/-- At a valid permutation vector, reindex the slots of a tuple. -/
def reorder (a : Fin k → Fin n) (p : Vec) (r : Fin k) : Fin n :=
  if h : atSlot p r.val < k then a ⟨atSlot p r.val,h⟩ else a r

theorem reorder_perm (a : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    reorder a (permCode σ) = a ∘ σ := by
  funext r
  have eq : atSlot (permCode σ) r.val = (σ r).val := at_slots σ r
  simp [reorder,eq]

def allOrders (k : ℕ) (f : Vec → Form n) : Form n :=
  conjunction n ((permutations k).map f)

theorem code_allOrders (k : ℕ) (f : Vec → Form n) (g : Vec → ℕ)
    (h : ∀ σ : Equiv.Perm (Fin k), (f (permCode σ)).code = g (permCode σ)) :
    (allOrders k f).code = everyOrder n k g := by
  rw [allOrders,code_conjunction,List.map_map,everyOrder]
  apply congrArg (conjoin n)
  apply List.map_congr_left
  intro p hp
  obtain ⟨σ,rfl⟩ := (mem_permutations k p).mp hp
  exact h σ

def anyOrder (k : ℕ) (f : Vec → Form n) : Form n :=
  (allOrders k fun p => (f p).not).not

theorem code_anyOrder (k : ℕ) (f : Vec → Form n) (g : Vec → ℕ)
    (h : ∀ σ : Equiv.Perm (Fin k), (f (permCode σ)).code = g (permCode σ)) :
    (anyOrder k f).code = someOrder n k g := by
  rw [anyOrder,BoundedFormula.code_not,someOrder]
  exact congrArg FormulaCode.not (code_allOrders _ _ _ fun σ => by
    rw [BoundedFormula.code_not,h σ])

def transferForm (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y : Fin (width (i+2)) → Fin n) : Form n :=
  .rel (transferSymbol (i+1)) (slot ∘ transferPack (i+1) z a y)

theorem code_transferForm (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y : Fin (width (i+2)) → Fin n) :
    (transferForm z a y).code = transferAtomCode n i z (slots a) (slots y) := by
  rw [transferForm,code_rel,transfer_slots]
  rfl

def unaryForm (r : lang.Relations 1) (x : Fin n) : Form n := .rel r (slot ∘ ![x])

theorem code_unaryForm (r : lang.Relations 1) (x : Fin n) :
    (unaryForm r x).code = unaryCode n (symbolCode ⟨1,r⟩) x := code_rel r ![x]

def eqForm (x y : Fin n) : Form n := .equal (slot x) (slot y)

theorem code_eqForm (x y : Fin n) :
    (eqForm x y).code = GraphValidity.equalCode n x y := by
  rw [BoundedFormula.code_def]
  rfl

def edgeForm (a : Fin (width (i+1)) → Fin n) (t : Fin n) : Form n :=
  RowTyping.atom (i+1) (fun _ => a) t t

theorem code_edgeForm (a : Fin (width (i+1)) → Fin n) (t : Fin n) :
    (edgeForm a t).code = edgeCode n i (slots a) t := by
  rw [edgeForm,code_tableAtom,rowSlots,List.ofFn_const]
  rfl

def distinctForm (a : Fin k → Fin n) : Form n :=
  allFin fun r => allFin fun s => sign (decide (r.val = s.val)) (eqForm (a r) (a s))

theorem code_distinctForm (a : Fin k → Fin n) :
    (distinctForm a).code = distinctCode n k (slots a) := by
  unfold distinctForm distinctCode
  refine code_allFin _ _ fun r => code_allFin _ _ fun s => ?_
  rw [code_sign,code_eqForm,at_slots,at_slots]

def verticesForm (i : ℕ) (a : Fin k → Fin n) : Form n :=
  allFin fun r => unaryForm (SortTag.vertices i).symbol (a r)

theorem code_verticesForm (i : ℕ) (a : Fin k → Fin n) :
    (verticesForm i a).code = collect n (slots a)
      (fun x => unaryCode n (symbolCode ⟨1,(SortTag.vertices i).symbol⟩) x) := by
  rw [verticesForm,allFin,code_conjunction,collect,slots,List.map_ofFn,List.map_ofFn]
  exact congrArg (conjoin n) (congrArg List.ofFn (funext fun r => code_unaryForm _ (a r)))

def listedForm (a : Fin (width (i+1)) → Fin n) (t : Fin n) : Form n :=
  edgeForm a t ⊓ (verticesForm i a ⊓ distinctForm a)

theorem code_listedForm (a : Fin (width (i+1)) → Fin n) (t : Fin n) :
    (listedForm a t).code = listedCode n i (slots a) t := by
  rw [listedForm,BoundedFormula.code_inf,BoundedFormula.code_inf,code_edgeForm,
    code_verticesForm,code_distinctForm]
  rfl

def constantForm (a : Fin k → Fin n) (z : Fin n) : Form n :=
  allFin fun r => eqForm (a r) z

theorem code_constantForm (a : Fin k → Fin n) (z : Fin n) :
    (constantForm a z).code = constantCode n z (slots a) := by
  rw [constantForm,allFin,code_conjunction,constantCode,collect,slots,List.map_ofFn,List.map_ofFn]
  exact congrArg (conjoin n) (congrArg List.ofFn (funext fun r => code_eqForm (a r) z))

def sameForm (a b : Fin k → Fin n) : Form n := allFin fun r => eqForm (a r) (b r)

theorem code_sameForm (a b : Fin k → Fin n) :
    (sameForm a b).code = sameCode n k (slots a) (slots b) := by
  unfold sameForm sameCode
  refine code_allFin _ _ fun r => ?_
  rw [code_eqForm,at_slots,at_slots]

end Transfer

end VCSimpler.FO.Auxiliary.EffectiveDiagram
