module

public import VCSimpler.FO.AuxiliaryEffectiveAxiomsPacked
public import VCSimpler.FO.AuxiliaryEffectiveAxiomsMatrix

/-! # Effective matrices for comparing transport weights -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch

namespace Transport

variable {α : Type} [Primcodable α] {k i j : ℕ}

def eitherCode (a b : ℕ) := FormulaCode.imp (FormulaCode.not a) b

theorem prEither : Primrec₂ eitherCode :=
  to₂ (FormulaCode.primrec₂_imp.comp (FormulaCode.primrec_not.comp fst) snd)

theorem either_codes {c d : ℕ} {P Q : Sem k} (a : Codes k c P) (b : Codes k d Q) :
    Codes k (eitherCode c d) (fun M _ v => P M v ∨ Q M v) :=
  (a.neg.imp b).congr fun _ _ _ => by tauto

def slots (a : Fin j → Fin k) := List.ofFn (Fin.val ∘ a)

theorem slots_mem (a : Fin j → Fin k) (x : ℕ) :
    x ∈ slots a ↔ ∃ i, (a i).val = x := List.mem_ofFn' _ _

def definedCode (k i z : ℕ) (a y : List ℕ) :=
  FormulaCode.inf (transferAtomCode k i z a y)
    (FormulaCode.not (collect k y fun x => GraphValidity.equalCode k x z))

theorem prDefined {u l z : α → ℕ} {a y : α → List ℕ}
    (hu : Primrec u) (hl : Primrec l) (hz : Primrec z) (ha : Primrec a) (hy : Primrec y) :
    Primrec fun p => definedCode (u p) (l p) (z p) (a p) (y p) :=
  FormulaCode.primrec₂_inf.comp (primrec_transferAtomCode hu hl hz ha hy)
    (FormulaCode.primrec_not.comp (primrec_collect hu hy
      (to₂ (GraphValidity.prim_equal (hu.comp fst) snd (hz.comp fst)))))

theorem defined_codes (z : Fin k) (a : Fin (width (i+1)) → Fin k)
    (y : Fin (width (i+2)) → Fin k) :
    Codes k (definedCode k i z (slots a) (slots y))
      (fun _ _ w => DefinedTransfer (i+1) (w z) (w ∘ a) (w ∘ y)) := by
  have c := codes_collect (fun j => (y j).val) (slots_mem y)
    (fun x => GraphValidity.equalCode k x z)
    (fun j _ _ w => w (y j) = w z) (fun j => codes_equal _ _)
  exact ((codes_transferAtom z a y).inf c.neg).congr fun _ _ _ => by
    simp only [DefinedTransfer,ne_eq,funext_iff,Function.comp_apply]

def ltCode (k u v : ℕ) := relCode k (symbolCode ⟨2,ltSymbol⟩,[u,v])

theorem prLt {c u v : α → ℕ} (hc : Primrec c) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun p => ltCode (c p) (u p) (v p) :=
  primrec_relCode.comp hc (Primrec.pair (const _)
    (list_cons.comp hu (list_cons.comp hv (const []))))

theorem lt_codes (u v : Fin k) : Codes k (ltCode k u v) (fun _ _ w => Below (w u) (w v)) := by
  apply (codes_rel ltSymbol ![u,v]).congr
  intro M _ w
  rw [Below,show w ∘ ![u,v] = ![w u,w v] by funext x; fin_cases x <;> rfl]

def wtCode (k l x y u : ℕ) := relCode k (symbolCode ⟨3,weightSymbol l⟩,[x,y,u])

theorem prWt {c l x y u : α → ℕ} (hc : Primrec c) (hl : Primrec l)
    (hx : Primrec x) (hy : Primrec y) (hu : Primrec u) :
    Primrec fun p => wtCode (c p) (l p) (x p) (y p) (u p) :=
  primrec_relCode.comp hc (Primrec.pair (primrec_weightSymbol.comp hl)
    (list_cons.comp hx (list_cons.comp hy (list_cons.comp hu (const [])))))

theorem wt_codes (l : ℕ) (x y u : Fin k) :
    Codes k (wtCode k l x y u) (fun _ _ w => Weight l (w x) (w y) (w u)) := by
  apply (codes_rel (weightSymbol l) ![x,y,u]).congr
  intro M _ w
  rw [Weight,show w ∘ ![x,y,u] = ![w x,w y,w u] by funext j; fin_cases j <;> rfl]

def valueCode (k l : ℕ) (a b : List ℕ) (u : ℕ) :=
  eitherCode (relCode k (thresholdCode 0,[u]))
    (alternatives k (a ++ b) fun x => alternatives k (a ++ b) fun y => wtCode k l x y u)

theorem prValue {c l u : α → ℕ} {a b : α → List ℕ} (hc : Primrec c) (hl : Primrec l)
    (ha : Primrec a) (hb : Primrec b) (hu : Primrec u) :
    Primrec fun p => valueCode (c p) (l p) (a p) (b p) (u p) := by
  have e := list_append.comp ha hb
  exact prEither.comp (primrec_relCode.comp hc (Primrec.pair (const _) (list_cons.comp hu (const []))))
    (primrec_alternatives hc e (to₂ (primrec_alternatives (hc.comp fst) (e.comp fst)
      (to₂ (prWt (hc.comp (fst.comp fst)) (hl.comp (fst.comp fst)) (snd.comp fst) snd
        (hu.comp (fst.comp fst)))))))

theorem value_codes (l : ℕ) (a b : Fin j → Fin k) (u : Fin k) :
    Codes k (valueCode k l (slots a) (slots b) u)
      (fun _ _ w => w u ∈ weightValues l (Set.range (w ∘ a) ∪ Set.range (w ∘ b))) := by
  let f := Sum.elim a b
  have cv (x : ℕ) : x ∈ slots a ++ slots b ↔ ∃ i, (f i).val = x := by
    simp only [List.mem_append,slots_mem,Sum.exists,f,Sum.elim_inl,Sum.elim_inr]
  have z : Codes k (relCode k (thresholdCode 0,[u])) (fun _ _ w => Threshold 0 (w u)) := by
    apply (codes_rel (thresholdSymbol 0) ![u]).congr
    intro M _ w
    rw [Threshold,show w ∘ ![u] = ![w u] by funext x; fin_cases x; rfl]
  have c := codes_alternatives (fun i => (f i).val) cv
    (fun x => alternatives k (slots a ++ slots b) fun y => wtCode k l x y u)
    (fun i _ _ w => ∃ r, Weight l (w (f i)) (w (f r)) (w u))
    (fun i => codes_alternatives (fun r => (f r).val) cv (fun y => wtCode k l (f i) y u)
      (fun r _ _ w => Weight l (w (f i)) (w (f r)) (w u)) (fun _ => wt_codes ..))
  refine (either_codes z c).congr ?_
  intro M _ w
  rw [← Set.Sum.elim_range, ← Sum.comp_elim]
  simp only [weightValues,Set.mem_ofPred_eq,Set.exists_range_iff,Function.comp_apply,f]

end Transport

end VCSimpler.FO.Auxiliary.EffectiveDiagram
