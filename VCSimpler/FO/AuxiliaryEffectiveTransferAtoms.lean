module

public import VCSimpler.FO.AuxiliaryEffectiveAxiomsMatrix
public import VCSimpler.FO.AuxiliaryEffectiveAxiomsPacked
public import VCSimpler.FO.AuxiliaryEffectiveMapsBasic

/-! # Effective tests for the domain and codomain of S4 transfers -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti Primrec
open EffectiveSearch EffectiveLegal EffectiveMaps

namespace Transfer

variable {α : Type} [Primcodable α] {n k i : ℕ}

/-- Bound variable positions in a tuple, in order. -/
abbrev slots (a : Fin k → Fin n) : Vec := List.ofFn (Fin.val ∘ a)

theorem at_slots (a : Fin k → Fin n) (j : Fin k) :
    atSlot (slots a) j.val = (a j).val := atSlot_ofFn _ _

theorem fin_span (k j : ℕ) : j ∈ List.range k ↔ ∃ r : Fin k, r.val = j := by
  rw [List.mem_range]
  exact ⟨fun h => ⟨⟨j,h⟩,rfl⟩,fun ⟨r,h⟩ => h ▸ r.isLt⟩

theorem slots_span (a : Fin k → Fin n) (j : ℕ) :
    j ∈ slots a ↔ ∃ r, (a r).val = j := by
  rw [slots, List.mem_ofFn']
  rfl

theorem codes_sup {p q : ℕ} {P Q : Sem n} (a : Codes n p P) (b : Codes n q Q) :
    Codes n (FormulaCode.sup p q) (fun M _ v => P M v ∨ Q M v) := by
  obtain ⟨φ,h,rfl,k⟩ := a
  obtain ⟨ψ,l,rfl,j⟩ := b
  exact ⟨φ ⊔ ψ,h.sup l,BoundedFormula.code_sup _ _,fun M _ v =>
    BoundedFormula.realize_sup.trans (or_congr (k M v) (j M v))⟩

def unaryCode (n : ℕ) (s : Symbol) (x : ℕ) := relCode n (s,[x])

theorem primrec_unaryCode {m x : α → ℕ} {s : α → Symbol}
    (hm : Primrec m) (hs : Primrec s) (hx : Primrec x) :
    Primrec fun p => unaryCode (m p) (s p) (x p) :=
  primrec_relCode.comp hm (hs.pair (list_cons.comp hx (const [])))

theorem codes_unary (r : lang.Relations 1) (x : Fin n) :
    Codes n (unaryCode n (symbolCode ⟨1,r⟩) x) (fun _ _ v => RelMap r ![v x]) := by
  refine (codes_rel r ![x]).congr ?_
  intro M _ v
  rw [show v ∘ ![x] = ![v x] from funext fun j => by fin_cases j; rfl]

def edgeCode (n i : ℕ) (a : Vec) (t : ℕ) :=
  tableAtomCode n i (List.replicate (i+1) a) t t

theorem primrec_edgeCode {m j t : α → ℕ} {a : α → Vec}
    (hm : Primrec m) (hj : Primrec j) (ha : Primrec a) (ht : Primrec t) :
    Primrec fun p => edgeCode (m p) (j p) (a p) (t p) := by
  refine primrec_tableAtomCode hm hj ?_ ht ht
  apply (list_map (prRange (prSucc hj)) (to₂ (ha.comp fst))).of_eq
  intro p
  simp

theorem codes_edge (a : Fin (width (i+1)) → Fin n) (t : Fin n) :
    Codes n (edgeCode n i (slots a) t) (fun _ _ v => MapClause.EdgeAt (i+1) (v ∘ a) (v t)) := by
  have h := codes_tableAtom (i := i) (fun _ => a) t t
  rw [rowSlots,List.ofFn_const] at h
  exact h

/-- Preserve the equality diagram of the indices when reading a listing.
The same slot may occur several times before evaluation. -/
def distinctCode (n k : ℕ) (a : Vec) :=
  collect n (List.range k) fun r => collect n (List.range k) fun s =>
    signed (decide (r = s)) (GraphValidity.equalCode n (atSlot a r) (atSlot a s))

theorem primrec_distinctCode {m l : α → ℕ} {a : α → Vec}
    (hm : Primrec m) (hl : Primrec l) (ha : Primrec a) :
    Primrec fun p => distinctCode (m p) (l p) (a p) := by
  have b : Primrec (fun p : (α × ℕ) × ℕ => a p.1.1) := ha.comp (fst.comp fst)
  exact primrec_collect hm (prRange hl) (to₂
    (primrec_collect (hm.comp fst) (prRange (hl.comp fst)) (to₂
      (primrec_signed.comp (Primrec.eq.decide.comp (snd.comp fst) snd)
        (GraphValidity.prim_equal (hm.comp (fst.comp fst))
          (prAtSlot b (snd.comp fst)) (prAtSlot b snd))))))

theorem codes_distinct (a : Fin k → Fin n) :
    Codes n (distinctCode n k (slots a)) (fun _ _ v => Function.Injective (v ∘ a)) := by
  let R : Fin k → Fin k → Sem n :=
    fun r s _ _ v => v (a r) = v (a s) ↔ r.val = s.val
  unfold distinctCode
  refine (codes_collect Fin.val (fin_span k) _ (fun r M _ v => ∀ s, R r s M v) ?_).congr ?_
  · intro r
    refine codes_collect Fin.val (fin_span k) _ (R r) ?_
    intro s
    rw [at_slots,at_slots]
    exact ((codes_equal (a r) (a s)).signed (decide (r.val = s.val))).congr
      fun _ _ _ => by simp [R]
  intro M _ v
  simp only [R,Fin.val_inj]
  exact ⟨fun h _ _ => (h _ _).mp,fun h _ _ => h.eq_iff⟩

def listedCode (n i : ℕ) (a : Vec) (t : ℕ) :=
  FormulaCode.inf (edgeCode n i a t)
    (FormulaCode.inf (collect n a fun x =>
      unaryCode n (symbolCode ⟨1,(SortTag.vertices i).symbol⟩) x)
      (distinctCode n (width (i+1)) a))

theorem primrec_listedCode {m j t : α → ℕ} {a : α → Vec}
    (hm : Primrec m) (hj : Primrec j) (ha : Primrec a) (ht : Primrec t) :
    Primrec fun p => listedCode (m p) (j p) (a p) (t p) :=
  FormulaCode.primrec₂_inf.comp (primrec_edgeCode hm hj ha ht)
    (FormulaCode.primrec₂_inf.comp (primrec_collect hm ha (to₂
      (primrec_unaryCode (hm.comp fst) (primrec_verticesSymbol.comp (hj.comp fst)) snd)))
      (primrec_distinctCode hm (prWidth (prSucc hj)) ha))

theorem codes_listed (a : Fin (width (i+1)) → Fin n) (t : Fin n) :
    Codes n (listedCode n i (slots a) t)
      (fun _ _ v => MapClause.Listed (i+1) (v ∘ a) (v t)) :=
  (codes_edge a t).inf ((codes_collect (fun r => (a r).val) (slots_span a)
    (fun x => unaryCode n (symbolCode ⟨1,(SortTag.vertices i).symbol⟩) x)
    (fun r _ _ v => Vertex i (v (a r)))
    (fun r => codes_unary _ (a r))).inf (codes_distinct a))

def constantCode (n z : ℕ) (a : Vec) :=
  collect n a fun x => GraphValidity.equalCode n x z

theorem primrec_constantCode {m z : α → ℕ} {a : α → Vec}
    (hm : Primrec m) (hz : Primrec z) (ha : Primrec a) :
    Primrec fun p => constantCode (m p) (z p) (a p) :=
  primrec_collect hm ha (to₂ (GraphValidity.prim_equal (hm.comp fst) snd (hz.comp fst)))

theorem codes_constant (a : Fin k → Fin n) (z : Fin n) :
    Codes n (constantCode n z (slots a)) (fun _ _ v => v ∘ a = fun _ => v z) :=
  (codes_collect (fun r => (a r).val) (slots_span a)
    (fun x => GraphValidity.equalCode n x z) (fun r _ _ v => v (a r) = v z)
    (fun r => codes_equal (a r) z)).congr fun _ _ _ => funext_iff.symm

def sameCode (n k : ℕ) (a b : Vec) :=
  collect n (List.range k) fun j => GraphValidity.equalCode n (atSlot a j) (atSlot b j)

theorem primrec_sameCode {m l : α → ℕ} {a b : α → Vec}
    (hm : Primrec m) (hl : Primrec l) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun p => sameCode (m p) (l p) (a p) (b p) :=
  primrec_collect hm (prRange hl) (to₂ (GraphValidity.prim_equal (hm.comp fst)
    (prAtSlot (ha.comp fst) snd) (prAtSlot (hb.comp fst) snd)))

theorem codes_same (a b : Fin k → Fin n) :
    Codes n (sameCode n k (slots a) (slots b)) (fun _ _ v => v ∘ a = v ∘ b) := by
  unfold sameCode
  refine (codes_collect Fin.val (fin_span k) _ (fun j _ _ v => v (a j) = v (b j))
    ?_).congr fun _ _ _ => funext_iff.symm
  intro j
  rw [at_slots,at_slots]
  exact codes_equal _ _

end Transfer

end VCSimpler.FO.Auxiliary.EffectiveDiagram
