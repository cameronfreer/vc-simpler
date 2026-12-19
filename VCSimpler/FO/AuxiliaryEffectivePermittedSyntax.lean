module

public import VCSimpler.FO.AuxiliaryEffectivePermittedFamily

/-! # Constructing the exclusion sentences before numerical encoding

The compiler builds bounded formulas from the finite lists of slots
and relation atoms. This lets callers inspect a sentence without
first evaluating its potentially very large Gödel code.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram.Exclusion

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti

variable {n h : ℕ}

def sign (b : Bool) (φ : Form n) : Form n := bif b then φ else φ.not

theorem code_sign (b : Bool) (φ : Form n) :
    (sign b φ).code = signed b φ.code := by
  cases b
  · exact BoundedFormula.code_not _
  · rfl

def conjunction (n : ℕ) (l : List (Form n)) : Form n :=
  l.foldr (· ⊓ ·) ⊤

theorem code_conjunction (n : ℕ) (l : List (Form n)) :
    (conjunction n l).code = conjoin n (l.map BoundedFormula.code) := by
  induction l with
  | nil => exact BoundedFormula.code_top
  | cons φ l ih =>
    change (φ ⊓ conjunction n l).code = FormulaCode.inf φ.code (conjoin n _)
    rw [BoundedFormula.code_inf,ih]

def equalityForm (n i j : ℕ) : Form n :=
  if hi : i < n then
    if hj : j < n then sign (decide (i = j)) (.equal (slot ⟨i,hi⟩) (slot ⟨j,hj⟩))
    else ⊤
  else ⊤

def equalityList (n : ℕ) :=
  (List.range n).flatMap fun i => (List.range n).map (equalityForm n i)

theorem code_equalityList (n : ℕ) :
    (equalityList n).map BoundedFormula.code = equalities n (List.range n) := by
  rw [equalityList,List.map_flatMap,equalities]
  apply List.flatMap_congr
  intro i hi
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  rw [Function.comp_apply,equalityForm,dite_eq_left (List.mem_range.mp hi),
    dite_eq_left (List.mem_range.mp hj),code_sign]
  congr 1
  rw [BoundedFormula.code_def]
  rfl

/-- Out-of-bounds coordinates are excluded by cell enumeration. -/
def relForm (n : ℕ) (s : Relation) (xs : List ℕ) : Form n :=
  if h : ∀ i : Fin s.1, xs.getD i.val 0 < n then
    .rel s.2 (slot ∘ fun i => ⟨xs.getD i.val 0,h i⟩)
  else ⊤

def atomForm (n : ℕ) (a : Atom) : Form n :=
  match (Encodable.decode (encode a.1) : Option Relation) with
  | none => ⊤
  | some s => relForm n s a.2

theorem code_atomForm (s : Relation) (a : Fin s.1 → Fin n) :
    (atomForm n (symbolCode s,List.ofFn (Fin.val ∘ a))).code =
      relCode n (symbolCode s,List.ofFn (Fin.val ∘ a)) := by
  have get (i : Fin s.1) : (List.ofFn (Fin.val ∘ a)).getD i.val 0 = (a i).val := by
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
    rfl
  have ht (i : Fin s.1) : (List.ofFn (Fin.val ∘ a)).getD i.val 0 < n :=
    (get i).symm ▸ (a i).isLt
  simp only [atomForm,encode_symbolCode,Encodable.encodek,relForm,dite_eq_left ht]
  rw [code_rel]
  exact congrArg (fun l => relCode n (symbolCode s,l)) (congrArg List.ofFn (funext get))

def literalForm (n : ℕ) (T : EffectiveDiagram.Table) (a : Atom) : Form n :=
  sign (holds T a) (atomForm n a)

theorem code_literalForm (T : EffectiveDiagram.Table) {a : Atom}
    (ha : a ∈ cells h n (List.range n)) :
    (literalForm n T a).code = literal n T a := by
  obtain ⟨s,t,rfl⟩ := (mem_cells (spans_range n) _).mp ha
  rw [literalForm,code_sign,literal]
  exact congrArg (signed _) (code_atomForm s.val t)

def body (h n : ℕ) (T : EffectiveDiagram.Table) : Form n :=
  conjunction n (equalityList n) ⊓
    conjunction n ((cells h n (List.range n)).map (literalForm n T))

theorem code_body (h n : ℕ) (T : EffectiveDiagram.Table) :
    (body h n T).code = matrix h n (List.range n) T := by
  rw [body,BoundedFormula.code_inf,code_conjunction,code_conjunction,code_equalityList,
    List.map_map,matrix]
  apply congrArg (FormulaCode.inf _)
  apply congrArg (conjoin n)
  exact List.map_congr_left fun _ h => code_literalForm T h

def sentence (p : Input) : lang.Sentence := (body p.1 p.2.1 p.2.2).not.alls

theorem code_sentence (p : Input) : (sentence p).code = code p := by
  rw [sentence,code_alls,BoundedFormula.code_not,code_body]
  rfl

end VCSimpler.FO.Auxiliary.EffectiveDiagram.Exclusion
