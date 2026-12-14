module

public import VCSimpler.FO.AuxiliaryEffectiveAgeBind

/-! # Recovering ordinary free variables from the first parameter slots

The decoder inverts the existing graph binding operation on every genuine
formula. A relation marker makes the following number an arity field even
when it has the same value as a logical connective.
-/

@[expose] public section

namespace VCSimpler.FO.EffectivePositive

open FirstOrder FirstOrder.Language HubFormulas Encodable Denumerable
open Auxiliary.EffectiveAge.Binding (bindCode)
open scoped EffectiveSearch.Graph

namespace Unbind

abbrev State := Bool × List ℕ

/-- Split a bound variable index at the free-variable count. -/
def term (n a : ℕ) : ℕ :=
  let p := (a / 2).unpair
  let i := (p.2 - 1).unpair.1 / 4
  let b := if i < n then 2 * i else 2 * (i - n) + 1
  2 * Nat.pair (p.1 - n) (encode [2 * b])

def step (n : ℕ) (s : State) (a : ℕ) : State :=
  (decide (a = 1), s.2 ++ [if a % 2 = 0 then term n a
    else if s.1 = true ∨ 7 < a then a - 4 * n else a])

theorem prim_term : Primrec₂ term := by
  have hp : Primrec fun x : ℕ × ℕ => (x.2 / 2).unpair :=
    Primrec.unpair.comp (Primrec.nat_div.comp .snd (.const 2))
  have hi : Primrec fun x : ℕ × ℕ => ((x.2 / 2).unpair.2 - 1).unpair.1 / 4 :=
    Primrec.nat_div.comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.nat_sub.comp (Primrec.snd.comp hp) (.const 1)))) (.const 4)
  have hb := Primrec.ite (Primrec.nat_lt.comp hi Primrec.fst)
    (Primrec.nat_mul.comp (.const 2) hi)
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hi .fst)))
  exact Primrec.nat_mul.comp (.const 2) (Primrec₂.natPair.comp
    (Primrec.nat_sub.comp (Primrec.fst.comp hp) .fst)
    (Primrec.encode.comp (Primrec.list_cons.comp (Primrec.nat_mul.comp (.const 2) hb)
      (.const []))))

theorem prim_step : Primrec₂ fun n (p : State × ℕ) => step n p.1 p.2 := by
  have a : Primrec fun x : ℕ × State × ℕ => x.2.2 := Primrec.snd.comp .snd
  have flag : Primrec fun x : ℕ × State × ℕ => x.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp .snd)
  have mark := (Primrec.eq.comp flag (Primrec.const true)).or
    (Primrec.nat_lt.comp (.const 7) a)
  exact ((Primrec.eq.comp a (.const 1)).decide.pair <|
    Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp .snd)) <|
      Primrec.list_cons.comp (Primrec.ite
        (Primrec.eq.comp (Primrec.nat_mod.comp a (.const 2)) (.const 0))
        (prim_term.comp .fst a)
        (Primrec.ite mark (Primrec.nat_sub.comp a (Primrec.nat_mul.comp (.const 4) .fst)) a))
        (.const [])).to₂

variable {n k : ℕ}

private def tok {α : Type} [Encodable α] (t : lang.Term (α ⊕ Fin k)) : ℕ :=
  2 * Nat.pair k (encode t)

private theorem step_var (n k i : ℕ) (l : List ℕ) :
    step n (false,l) (GraphValidity.variableCode (n+k) i) =
      (false, l ++ [2 * Nat.pair k
        (encode [2 * (if i < n then 2 * i else 2 * (i - n) + 1)])]) := by
  have ne (u : ℕ) : 2 * u ≠ 1 := by omega
  have div : 2 * (2 * i + 1) / 4 = i := by omega
  simp [step, term, GraphValidity.variableCode, ne, div]

private theorem step_tok (t : lang.Term (Fin n ⊕ Fin k)) (l : List ℕ) :
    step n (false,l) (tok (t.relabel (BoundedFormula.relabelAux
      (Sum.inr : Fin n → Empty ⊕ Fin n) k))) = (false,l ++ [tok t]) := by
  cases t with
  | func f _ => exact nomatch f
  | var v =>
    rcases v with i|i
    · change step n _ (GraphValidity.variableCode (n+k) i) =
        (false,l ++ [2 * Nat.pair k (encode [2 * (2 * i.val)])])
      rw [step_var, ite_eq_left i.isLt]
    · change step n _ (GraphValidity.variableCode (n+k) (n+i.val)) =
        (false,l ++ [2 * Nat.pair k (encode [2 * (2 * i.val + 1)])])
      rw [step_var, ite_eq_right (by omega), Nat.add_sub_cancel_left]

private def num (k : ℕ) := 2 * (2 * k + 1) + 1

private theorem step_num (n k : ℕ) (b : Bool) (l : List ℕ) (h : b = true ∨ 2 ≤ k) :
    step n (b,l) (num (n+k)) = (false,l ++ [num k]) := by
  have ne : num (n+k) ≠ 1 := by unfold num; omega
  have odd : num (n+k) % 2 ≠ 0 := by unfold num; omega
  have mark : b = true ∨ 7 < num (n+k) := h.imp_right fun _ => by unfold num; omega
  have sub : num (n+k) - 4*n = num k := by unfold num; omega
  simp only [step, ne, decide_false, odd, ite_false, mark, ite_true, sub]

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

private theorem scan (φ : lang.BoundedFormula (Fin n) k) (l : List ℕ) :
    (letters (φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n))).foldl (step n) (false,l) =
      (false,l ++ letters φ) := by
  induction φ generalizing l with
  | @falsum k =>
    change step n (false,l) (num (n+k+2)) = (false,l ++ [num (k+2)])
    rw [Nat.add_assoc, step_num _ _ _ _ (.inr (by omega))]
  | @equal k s t =>
    let f := BoundedFormula.relabelAux (Sum.inr : Fin n → Empty ⊕ Fin n) k
    change [tok (s.relabel f),tok (t.relabel f)].foldl (step n) (false,l) = _
    unfold f
    rw [List.foldl_cons, step_tok s, List.foldl_cons, step_tok t, List.foldl_nil,
      List.append_assoc]
    rfl
  | @rel k m r ts =>
    change Rel m at r
    cases r
    let f := BoundedFormula.relabelAux (Sum.inr : Fin n → Empty ⊕ Fin n) k
    change [1,num (n+k),tok ((ts 0).relabel f),tok ((ts 1).relabel f)].foldl
      (step n) (false,l) = _
    rw [List.foldl_cons, step_adj, List.foldl_cons, step_num _ _ _ _ (.inl rfl)]
    unfold f
    rw [List.foldl_cons, step_tok, List.foldl_cons, step_tok, List.foldl_nil]
    simp only [List.append_assoc]
    rfl
  | imp φ ψ ih ik =>
    rw [BoundedFormula.relabel_imp, letters_imp, letters_imp, List.foldl_cons, step_imp,
      List.foldl_append, ih, ik]
    simp [List.append_assoc]
  | all φ ih =>
    rw [BoundedFormula.relabel_all, letters_all, letters_all, List.foldl_cons, step_all, ih]
    simp

/-- Turn the first n parameter slots back into free variables. -/
def code (n c : ℕ) : ℕ :=
  Nat.pair (c.unpair.1 - n)
    (encode (((ofNat (List ℕ) c.unpair.2).foldl (step n) (false,[])).2))

theorem prim_code : Primrec₂ code := by
  have u : Primrec fun p : ℕ × ℕ => p.2.unpair := Primrec.unpair.comp .snd
  have r : Primrec fun p : ℕ × ℕ => ofNat (List ℕ) p.2.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp u)
  have ins : Primrec₂ fun (p : ℕ × ℕ) (q : State × ℕ) => step p.1 q.1 q.2 :=
    (prim_step.comp (Primrec.fst.comp .fst) .snd).to₂
  have out := Primrec.list_foldl r (Primrec.const (false, ([] : List ℕ))) ins
  exact (Primrec₂.natPair.comp (Primrec.nat_sub.comp (Primrec.fst.comp u) .fst)
    (Primrec.encode.comp (Primrec.snd.comp out))).to₂

theorem code_relabel (φ : lang.BoundedFormula (Fin n) k) :
    code n (φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).code = φ.code := by
  rw [code, BoundedFormula.unpair_code_fst, BoundedFormula.unpair_code_snd,
    ofNat_encode_list, ← letters, scan, List.nil_append, Nat.add_sub_cancel_left]
  simp only [letters, encode_list_map_encode, BoundedFormula.code_def]
  rfl

theorem code_bindCode (φ : lang.BoundedFormula (Fin n) k) :
    code n (bindCode n φ.code) = φ.code := by
  rw [← Auxiliary.EffectiveAge.Binding.code_bind φ, code_relabel]

end Unbind
end VCSimpler.FO.EffectivePositive
