module

public import VCSimpler.FO.AuxiliaryEffectiveTransferPerm

/-! # Checking a recorded transfer and supplying an output -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti Primrec
open EffectiveSearch EffectiveLegal EffectiveMaps

namespace Transfer

variable {α : Type} [Primcodable α] {n i : ℕ}

/-- The witness `t` names the first positive threshold. Both the source
and each defined output are tested for being listings at this threshold. -/
def typedCode (n i z : ℕ) (a y : Vec) (t : ℕ) :=
  FormulaCode.inf (unaryCode n (symbolCode ⟨1,(SortTag.nodes (i+1)).symbol⟩) z)
    (FormulaCode.inf (unaryCode n (thresholdCode 1) t)
      (FormulaCode.inf (listedCode n i a t)
        (FormulaCode.sup (constantCode n z y) (listedCode n (i+1) y t))))

theorem primrec_typedCode {m j z t : α → ℕ} {a y : α → Vec}
    (hm : Primrec m) (hj : Primrec j) (hz : Primrec z) (ha : Primrec a)
    (hy : Primrec y) (ht : Primrec t) :
    Primrec fun p => typedCode (m p) (j p) (z p) (a p) (y p) (t p) :=
  FormulaCode.primrec₂_inf.comp (primrec_unaryCode hm (primrec_nodesSymbol.comp (prSucc hj)) hz)
    (FormulaCode.primrec₂_inf.comp (primrec_unaryCode hm (const _) ht)
      (FormulaCode.primrec₂_inf.comp (primrec_listedCode hm hj ha ht)
        (FormulaCode.primrec₂_sup.comp (primrec_constantCode hm hz hy)
          (primrec_listedCode hm (prSucc hj) hy ht))))

theorem codes_typed (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y : Fin (width (i+2)) → Fin n) (t : Fin n) :
    Codes n (typedCode n i z (slots a) (slots y) t)
      (fun _ _ v => MapClause.Typed (i+1) (v z) (v ∘ a) (v ∘ y) (v t)) :=
  (codes_unary (SortTag.nodes (i+1)).symbol z).inf
    ((codes_unary (thresholdSymbol 1) t).inf ((codes_listed a t).inf
      (codes_sup (codes_constant y z) (codes_listed y t))))

/-- The second candidate output is universally quantified to enforce
uniqueness up to permutation. -/
def checkBody (n i z : ℕ) (a y y' : Vec) (t : ℕ) :=
  FormulaCode.imp (transferAtomCode n i z a y)
    (FormulaCode.inf (typedCode n i z a y t)
      (FormulaCode.inf (ordersCode n i z a y) (uniqueCode n i z a y y')))

theorem primrec_checkBody {m j z t : α → ℕ} {a y y' : α → Vec}
    (hm : Primrec m) (hj : Primrec j) (hz : Primrec z) (ha : Primrec a)
    (hy : Primrec y) (hy' : Primrec y') (ht : Primrec t) :
    Primrec fun p => checkBody (m p) (j p) (z p) (a p) (y p) (y' p) (t p) :=
  FormulaCode.primrec₂_imp.comp (primrec_transferAtomCode hm hj hz ha hy)
    (FormulaCode.primrec₂_inf.comp (primrec_typedCode hm hj hz ha hy ht)
      (FormulaCode.primrec₂_inf.comp (primrec_ordersCode hm hj hz ha hy)
        (primrec_uniqueCode hm hj hz ha hy hy')))

theorem codes_checkBody (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (y y' : Fin (width (i+2)) → Fin n) (t : Fin n) :
    Codes n (checkBody n i z (slots a) (slots y) (slots y') t)
      (fun _ _ v => MapClause.Check (i+1) (v z) (v ∘ a) (v ∘ y) (v ∘ y') (v t)) :=
  (codes_transferAtom z a y).imp ((codes_typed z a y t).inf
    ((codes_orders z a y).inf (codes_unique z a y y')))

/-- The output listing is existentially bound as a whole. A repeated child
is an output for an undefined map value. -/
def supplyBody (n i z : ℕ) (a : Vec) (t : ℕ) (y : Vec) :=
  FormulaCode.imp
    (FormulaCode.inf (unaryCode n (symbolCode ⟨1,(SortTag.nodes (i+1)).symbol⟩) z)
      (FormulaCode.inf (unaryCode n (thresholdCode 1) t) (edgeCode n i a t)))
    (transferAtomCode n i z a y)

theorem primrec_supplyBody {m j z t : α → ℕ} {a y : α → Vec}
    (hm : Primrec m) (hj : Primrec j) (hz : Primrec z) (ha : Primrec a)
    (ht : Primrec t) (hy : Primrec y) :
    Primrec fun p => supplyBody (m p) (j p) (z p) (a p) (t p) (y p) :=
  FormulaCode.primrec₂_imp.comp
    (FormulaCode.primrec₂_inf.comp (primrec_unaryCode hm (primrec_nodesSymbol.comp (prSucc hj)) hz)
      (FormulaCode.primrec₂_inf.comp (primrec_unaryCode hm (const _) ht)
        (primrec_edgeCode hm hj ha ht)))
    (primrec_transferAtomCode hm hj hz ha hy)

theorem codes_supplyBody (z : Fin n) (a : Fin (width (i+1)) → Fin n)
    (t : Fin n) (y : Fin (width (i+2)) → Fin n) :
    Codes n (supplyBody n i z (slots a) t (slots y))
      (fun _ _ v => MapClause.Active (i+1) (v z) (v ∘ a) (v t) →
        transfer (i+1) (v z) (v ∘ a) (v ∘ y)) :=
  ((codes_unary (SortTag.nodes (i+1)).symbol z).inf
    ((codes_unary (thresholdSymbol 1) t).inf (codes_edge a t))).imp
    (codes_transferAtom z a y)

end Transfer

end VCSimpler.FO.Auxiliary.EffectiveDiagram
