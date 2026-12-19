module

public import VCSimpler.FO.AuxiliaryEffectiveDiagramScheme
public import Mathlib.Data.List.GetD

/-! # Primitive recursive families of auxiliary axiom codes -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch

open UnsignedCode (Level)
open SignedCode (Transition)

/-- At level `n + 2` the stock includes both the level and its incoming transition.
This also covers the variable arities of table and transport symbols. -/
theorem primrec_stockSymbol (a : Level ⊕ Transition) :
    Primrec (fun n => symbolCode (pack (n+2) a)) := by
  have two : Primrec (fun n : ℕ => n+2) := succ.comp succ
  have tag : Primrec (fun n : ℕ => Nat.pair (n+2) (encode a)) :=
    Primrec₂.natPair.comp two (const _)
  apply Primrec.pair _ tag
  cases a with
  | inl v =>
    cases v
    · exact const 1
    · exact const 1
    · exact const 1
    · exact const 1
    · exact const 3
    · exact const 3
    · exact nat_add.comp (nat_mul.comp two (primrec_width.comp two)) (const 2)
  | inr v =>
    cases v with
    | parent => exact const 2
    | transport => exact nat_add.comp (nat_add.comp (const 1)
        (primrec_width.comp succ)) (primrec_width.comp two)

/-- Level indices in the clause families start at zero. -/
def levelSymbol (a : Level) : ℕ → Relation
  | 0 => pack 1 a
  | n+1 => pack (n+2) (.inl a)

theorem primrec_levelSymbol (a : Level) :
    Primrec (fun n => symbolCode (levelSymbol a n)) := by
  apply (nat_casesOn₁ (symbolCode (pack 1 a)) (primrec_stockSymbol (.inl a))).of_eq
  rintro (_|n) <;> rfl

theorem primrec_nodesSymbol : Primrec (fun n => symbolCode ⟨1,(SortTag.nodes n).symbol⟩) := by
  apply (primrec_levelSymbol .nodes).of_eq
  rintro (_|n) <;> rfl

theorem primrec_verticesSymbol :
    Primrec (fun n => symbolCode ⟨1,(SortTag.vertices n).symbol⟩) := by
  apply (primrec_levelSymbol .vertices).of_eq
  rintro (_|n) <;> rfl

theorem primrec_thresholdSymbol : Primrec (fun n => symbolCode ⟨1,thresholdSymbol n⟩) :=
  primrec_thresholdCode

theorem primrec_parentSymbol : Primrec (fun n => symbolCode ⟨2,parentSymbol n⟩) :=
  primrec_stockSymbol (.inr .parent)

theorem primrec_similaritySymbol : Primrec (fun n => symbolCode ⟨3,similaritySymbol n⟩) := by
  apply (primrec_levelSymbol .similarity).of_eq
  rintro (_|n) <;> rfl

theorem primrec_markSymbol : Primrec (fun n => symbolCode ⟨1,markSymbol n⟩) := by
  apply (primrec_levelSymbol .marked).of_eq
  rintro (_|n) <;> rfl

theorem primrec_weightSymbol : Primrec (fun n => symbolCode ⟨3,weightSymbol n⟩) := by
  apply (primrec_levelSymbol .weight).of_eq
  rintro (_|n) <;> rfl

variable {α : Type} [Primcodable α] {k : ℕ}

/-- A uniform rule for atoms, allowing both the arity and the context to vary. -/
theorem primrec_atomFamily {n m : α → ℕ} {r : (x : α) → lang.Relations (m x)}
    {a : (x : α) → Fin (m x) → Fin (n x)}
    (hn : Primrec n) (hr : Primrec fun x => symbolCode ⟨m x,r x⟩)
    (ha : Primrec fun x => List.ofFn (Fin.val ∘ a x)) :
    Primrec fun x => (BoundedFormula.rel (r x) (slot ∘ a x) : Form (n x)).code :=
  (primrec_relCode.comp hn (Primrec.pair hr ha)).of_eq fun _ => (code_rel _ _).symm

theorem primrec_unary {r : α → lang.Relations 1} {i : Fin k}
    (hr : Primrec fun x => symbolCode ⟨1,r x⟩) :
    Primrec fun x => (OrderClause.unary (r x) i).code := by
  apply (primrec_atomFamily (a := fun _ => ![i]) (const k) hr (const _)).of_eq
  intro x
  congr 1
  change BoundedFormula.rel _ _ = BoundedFormula.rel _ _
  congr 1
  funext t
  fin_cases t
  rfl

theorem primrec_binary {r : α → lang.Relations 2} {i j : Fin k}
    (hr : Primrec fun x => symbolCode ⟨2,r x⟩) :
    Primrec fun x => ((r x).boundedFormula₂ (slot i) (slot j) : Form k).code := by
  apply (primrec_atomFamily (a := fun _ => ![i,j]) (const k) hr (const _)).of_eq
  intro x
  congr 1
  change BoundedFormula.rel _ _ = BoundedFormula.rel _ _
  congr 1
  funext t
  fin_cases t <;> rfl

theorem primrec_ternary {r : α → lang.Relations 3} {i j l : Fin k}
    (hr : Primrec fun x => symbolCode ⟨3,r x⟩) :
    Primrec fun x => (NodeClause.ternary (r x) i j l).code := by
  apply (primrec_atomFamily (a := fun _ => ![i,j,l]) (const k) hr (const _)).of_eq
  intro x
  congr 1
  change BoundedFormula.rel _ _ = BoundedFormula.rel _ _
  congr 1
  funext t
  fin_cases t <;> rfl

theorem primrec_closeAll {n f : α → ℕ} (hn : Primrec n) (hf : Primrec f) :
    Primrec fun x => FormulaCode.all^[n x] (f x) :=
  nat_iterate (h := fun _ => FormulaCode.all) hn hf (to₂ (FormulaCode.primrec_all.comp snd))

/-- A uniform finite list at each stage, with the union exactly the codes of
the given axioms. The stages need not be nested and may be empty. -/
structure AxiomFamily (T : lang.Theory) where
  codes : ℕ → List ℕ
  primrec : Primrec codes
  spec : ∀ x, axiomCodes T x ↔ ∃ n, x ∈ codes n

namespace AxiomFamily

variable {U V : lang.Theory}

/-- Only the code lists have to be computable. There is no coding assumption
on the type of syntactic clauses. -/
def ofClauses {ι : Type} (sentence : ι → lang.Sentence) (batch : ℕ → List ι)
    (cover : ∀ c, ∃ n, c ∈ batch n)
    (h : Primrec fun n => (batch n).map fun c => (sentence c).code) :
    AxiomFamily (Set.range sentence) where
  codes n := (batch n).map fun c => (sentence c).code
  primrec := h
  spec x := by
    constructor
    · rintro ⟨_,⟨c,rfl⟩,hc⟩
      obtain ⟨n,hn⟩ := cover c
      exact ⟨n,List.mem_map.mpr ⟨c,hn,hc⟩⟩
    · rintro ⟨n,hn⟩
      obtain ⟨c,_,hc⟩ := List.mem_map.mp hn
      exact ⟨_,⟨c,rfl⟩,hc⟩

def union (a : AxiomFamily U) (b : AxiomFamily V) : AxiomFamily (U ∪ V) where
  codes n := a.codes n ++ b.codes n
  primrec := list_append.comp a.primrec b.primrec
  spec x := by
    simp only [List.mem_append, exists_or, ← a.spec, ← b.spec]
    constructor
    · rintro ⟨σ,h|h,e⟩
      · exact .inl ⟨σ,h,e⟩
      · exact .inr ⟨σ,h,e⟩
    · rintro (⟨σ,h,e⟩ | ⟨σ,h,e⟩)
      · exact ⟨σ,.inl h,e⟩
      · exact ⟨σ,.inr h,e⟩

theorem re (a : AxiomFamily U) : REPred (axiomCodes U) := by
  have eq : PrimrecRel (@Eq ℕ) := Primrec.eq
  have hp : PrimrecPred (fun p : ℕ × ℕ => p.1 ∈ a.codes p.2) :=
    (eq.exists_mem_list.comp (a.primrec.comp snd) fst).of_eq fun p => by simp
  exact (REPred.exists hp.computablePred.to_re).of_eq fun x => (a.spec x).symm

/-- Turn finite batches into a total numerical enumerator, using any one
known axiom for out-of-bounds positions. -/
def enumerate (a : AxiomFamily U) (d i : ℕ) : ℕ :=
  (a.codes i.unpair.1).getD i.unpair.2 d

theorem primrec_enumerate (a : AxiomFamily U) (d : ℕ) : Primrec (a.enumerate d) :=
  (list_getD d).comp (a.primrec.comp (fst.comp unpair)) (snd.comp unpair)

theorem range_enumerate (a : AxiomFamily U) {d : ℕ} (hd : axiomCodes U d) (x : ℕ) :
    x ∈ Set.range (a.enumerate d) ↔ axiomCodes U x := by
  constructor
  · rintro ⟨i,rfl⟩
    unfold enumerate
    by_cases h : i.unpair.2 < (a.codes i.unpair.1).length
    · rw [List.getD_eq_getElem _ _ h]
      exact (a.spec _).mpr ⟨_,List.getElem_mem h⟩
    · rwa [List.getD_eq_default _ _ (le_of_not_gt h)]
  · intro hx
    obtain ⟨n,hn⟩ := (a.spec x).mp hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hn
    exact ⟨Nat.pair n i, by simp only [enumerate, Nat.unpair_pair,
      List.getD_eq_getElem _ _ hi, he]⟩

end AxiomFamily

theorem re_axiomCodes_union {U V : lang.Theory} (hu : REPred (axiomCodes U))
    (hv : REPred (axiomCodes V)) : REPred (axiomCodes (U ∪ V)) := by
  apply (hu.or hv).of_eq
  intro x
  constructor
  · rintro (⟨σ,h,e⟩ | ⟨σ,h,e⟩)
    · exact ⟨σ,.inl h,e⟩
    · exact ⟨σ,.inr h,e⟩
  · rintro ⟨σ,h|h,e⟩
    · exact .inl ⟨σ,h,e⟩
    · exact .inr ⟨σ,h,e⟩

end VCSimpler.FO.Auxiliary.EffectiveDiagram
