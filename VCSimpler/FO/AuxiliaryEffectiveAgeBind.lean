module

public import VCSimpler.FO.AuxiliaryEffectiveAgeSyntax

/-! # Turning graph formula parameters into bound slots

The input uses ordinary free variables in `Fin n`. The one bit of state
distinguishes a relation's arity field from an implication or quantifier
marker. Old bound variables shift by n, while parameters occupy the first
n slots. The construction also works under nested quantifiers.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveAge

open FirstOrder FirstOrder.Language HubFormulas Encodable Denumerable
open scoped EffectiveSearch.Graph

namespace Binding

abbrev State := Bool × List ℕ

/-- In a term letter the pair holds the old context size and the code of
the one-letter variable term. Its variable has a free/bound tag. -/
def term (n a : ℕ) : ℕ :=
  let p := (a / 2).unpair
  let b := (p.2 - 1).unpair.1 / 2
  GraphValidity.variableCode (n + p.1) (if b % 2 = 0 then b / 2 else n + b / 2)

def step (n : ℕ) (s : State) (a : ℕ) : State :=
  (decide (a = 1), s.2 ++ [if a % 2 = 0 then term n a
    else if s.1 = true ∨ 7 < a then a + 4 * n else a])

theorem primrec_term : Primrec₂ term := by
  have hp : Primrec fun x : ℕ × ℕ => (x.2 / 2).unpair :=
    Primrec.unpair.comp (Primrec.nat_div.comp .snd (.const 2))
  have hb : Primrec fun x : ℕ × ℕ => ((x.2 / 2).unpair.2 - 1).unpair.1 / 2 :=
    Primrec.nat_div.comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.nat_sub.comp (Primrec.snd.comp hp) (.const 1)))) (.const 2)
  have i := Primrec.nat_div.comp hb (.const 2)
  exact GraphValidity.prim_variable (Primrec.nat_add.comp .fst (Primrec.fst.comp hp))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hb (.const 2)) (.const 0)) i
      (Primrec.nat_add.comp .fst i))

theorem primrec_step : Primrec₂ fun n (p : State × ℕ) => step n p.1 p.2 := by
  have a : Primrec fun x : ℕ × State × ℕ => x.2.2 := Primrec.snd.comp .snd
  have flag : Primrec fun x : ℕ × State × ℕ => x.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp .snd)
  have mark : PrimrecPred fun x : ℕ × State × ℕ => x.2.1.1 = true ∨ 7 < x.2.2 :=
    (Primrec.eq.comp flag (.const true)).or (Primrec.nat_lt.comp (.const 7) a)
  exact ((Primrec.eq.comp a (.const 1)).decide.pair <|
    Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp .snd)) <|
      Primrec.list_cons.comp (Primrec.ite
        (Primrec.eq.comp (Primrec.nat_mod.comp a (.const 2)) (.const 0))
        (primrec_term.comp .fst a)
        (Primrec.ite mark (Primrec.nat_add.comp a (Primrec.nat_mul.comp (.const 4) .fst)) a))
        (.const [])).to₂

variable {n k m : ℕ}

private def tok {α : Type} [Encodable α] (t : lang.Term (α ⊕ Fin k)) : ℕ :=
  2 * Nat.pair k (encode t)

private theorem step_var (n k b : ℕ) (l : List ℕ) :
    step n (false,l) (2 * Nat.pair k (encode [2 * b])) =
      (false, l ++ [GraphValidity.variableCode (n + k)
        (if b % 2 = 0 then b / 2 else n + b / 2)]) := by
  have ne (u : ℕ) : 2 * u ≠ 1 := by omega
  simp [step, term, ne]

private theorem step_tok (h : m ≤ n) (t : lang.Term (Fin m ⊕ Fin k)) (l : List ℕ) :
    step n (false,l) (tok t) = (false, l ++
      [tok (t.relabel (BoundedFormula.relabelAux
        (fun i => Sum.inr (Fin.castLE h i) : Fin m → Empty ⊕ Fin n) k))]) := by
  cases t with
  | func f _ => exact nomatch f
  | var v =>
    rcases v with i|i
    · change step n _ (2 * Nat.pair k (encode [2 * (2 * i.val)])) =
        (false,l ++ [GraphValidity.variableCode (n+k) i])
      rw [step_var]
      simp
    · change step n _ (2 * Nat.pair k (encode [2 * (2 * i.val + 1)])) =
        (false,l ++ [GraphValidity.variableCode (n+k) (n+i.val)])
      rw [step_var]
      rw [ite_eq_right (by omega), show (2 * i.val + 1) / 2 = i.val by omega]

private def num (k : ℕ) := 2 * (2 * k + 1) + 1

private theorem step_num (n k : ℕ) (b : Bool) (l : List ℕ) (h : b = true ∨ 2 ≤ k) :
    step n (b,l) (num k) = (false,l ++ [num (n+k)]) := by
  have ne : num k ≠ 1 := by unfold num; omega
  have odd : num k % 2 ≠ 0 := by unfold num; omega
  have mark : b = true ∨ 7 < num k := h.imp_right fun _ => by unfold num; omega
  have add : num k + 4*n = num (n+k) := by unfold num; omega
  simp only [step, ne, decide_false, odd, ite_false, mark, ite_true, add]

private def letters {α : Type} [Encodable α] (φ : lang.BoundedFormula α k) :=
  φ.listEncode.map encode

private theorem letters_imp {α : Type} [Encodable α] (φ ψ : lang.BoundedFormula α k) :
    letters (φ.imp ψ) = 3 :: (letters φ ++ letters ψ) := by
  simp only [letters, BoundedFormula.listEncode, List.map_append, List.map_cons]
  rfl

private theorem letters_all {α : Type} [Encodable α] (φ : lang.BoundedFormula α (k+1)) :
    letters φ.all = 7 :: letters φ := rfl

private theorem step_imp (n : ℕ) (l : List ℕ) : step n (false,l) 3 = (false,l ++ [3]) := rfl

private theorem step_all (n : ℕ) (l : List ℕ) : step n (false,l) 7 = (false,l ++ [7]) := rfl

private theorem step_adj (n : ℕ) (l : List ℕ) : step n (false,l) 1 = (true,l ++ [1]) := rfl

private theorem scan (h : m ≤ n) (φ : lang.BoundedFormula (Fin m) k) (l : List ℕ) :
    (letters φ).foldl (step n) (false,l) =
      (false,l ++ letters (φ.relabel
        (fun i => Sum.inr (Fin.castLE h i) : Fin m → Empty ⊕ Fin n))) := by
  induction φ generalizing l with
  | @falsum k =>
    change step n (false,l) (num (k+2)) = (false,l ++ [num (n+k+2)])
    rw [step_num _ _ _ _ (.inr (by omega)), Nat.add_assoc]
  | equal s t =>
    change [tok s,tok t].foldl (step n) (false,l) = _
    rw [List.foldl_cons, step_tok h, List.foldl_cons, step_tok h, List.foldl_nil,
      List.append_assoc]
    rfl
  | @rel k m r ts =>
    change Rel m at r
    cases r
    change [1,num k,tok (ts 0),tok (ts 1)].foldl (step n) (false,l) = _
    rw [List.foldl_cons, step_adj, List.foldl_cons, step_num _ _ _ _ (.inl rfl),
      List.foldl_cons, step_tok h, List.foldl_cons, step_tok h, List.foldl_nil]
    simp only [List.append_assoc]
    rfl
  | imp φ ψ ih ik =>
    rw [BoundedFormula.relabel_imp, letters_imp, letters_imp, List.foldl_cons, step_imp,
      List.foldl_append, ih, ik]
    simp [List.append_assoc]
  | all φ ih =>
    rw [BoundedFormula.relabel_all, letters_all, letters_all, List.foldl_cons, step_all, ih]
    simp

/-- Move n free variables into the binding context of the input formula. -/
def bindCode (n c : ℕ) : ℕ :=
  Nat.pair (n + c.unpair.1)
    (encode (((ofNat (List ℕ) c.unpair.2).foldl (step n) (false,[])).2))

theorem primrec_bindCode : Primrec₂ bindCode := by
  have u : Primrec fun p : ℕ × ℕ => p.2.unpair := Primrec.unpair.comp .snd
  have r : Primrec fun p : ℕ × ℕ => ofNat (List ℕ) p.2.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp u)
  have ins : Primrec₂ fun (p : ℕ × ℕ) (q : State × ℕ) => step p.1 q.1 q.2 :=
    (primrec_step.comp (Primrec.fst.comp .fst) .snd).to₂
  have out := Primrec.list_foldl r (Primrec.const (false, ([] : List ℕ))) ins
  exact (Primrec₂.natPair.comp (Primrec.nat_add.comp .fst (Primrec.fst.comp u))
    (Primrec.encode.comp (Primrec.snd.comp out))).to₂

theorem code_bind_prefix (h : m ≤ n) (φ : lang.BoundedFormula (Fin m) k) :
    (φ.relabel (fun i => Sum.inr (Fin.castLE h i) : Fin m → Empty ⊕ Fin n)).code =
      bindCode n φ.code := by
  rw [bindCode, BoundedFormula.unpair_code_fst, BoundedFormula.unpair_code_snd,
    ofNat_encode_list, ← letters, scan h, List.nil_append]
  simp only [letters, encode_list_map_encode, BoundedFormula.code_def]
  rfl

theorem code_bind (φ : lang.BoundedFormula (Fin n) k) :
    (φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).code = bindCode n φ.code :=
  code_bind_prefix le_rfl φ

end Binding

end VCSimpler.FO.Auxiliary.EffectiveAge
