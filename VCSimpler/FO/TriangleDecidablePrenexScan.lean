module

public import VCSimpler.FO.TriangleEffectivePrenex

/-! # Counting binders on the actual adjacency formula codes

The token 7 denotes a universal binder, except immediately after an
adjacency symbol, where it can be the number of variables in scope.
An existential binder contributes one universal binder between negations.
-/

@[expose] public section

namespace VCSimpler.FO.EffectivePrenex.Scan

open FirstOrder FirstOrder.Language HubFormulas GraphValidity TauCeti Encodable Denumerable
open scoped EffectiveSearch.Graph

variable {n : ℕ}

/-- The token stream, omitting the ambient arity. -/
def tokens (x : ℕ) := ofNat (List ℕ) x.unpair.2

theorem prim_tokens : Primrec tokens :=
  (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)

theorem tokens_imp (φ ψ : Form n) :
    tokens (φ.imp ψ).code = 3 :: (tokens φ.code ++ tokens ψ.code) := by
  simp only [BoundedFormula.code_imp,FormulaCode.imp_def,tokens,Nat.unpair_pair,ofNat_encode]

theorem tokens_all (φ : Form (n+1)) : tokens φ.all.code = 7 :: tokens φ.code := by
  simp only [BoundedFormula.code_all,FormulaCode.all_def,tokens,Nat.unpair_pair,ofNat_encode]

theorem tokens_bot (n : ℕ) : tokens (⊥ : Form n).code = [4*n+11] := by
  simp only [BoundedFormula.code_bot,FormulaCode.bot_def,tokens,Nat.unpair_pair,ofNat_encode]

theorem tokens_ex (φ : Form (n+1)) :
    tokens φ.ex.code = 3 :: 7 :: 3 :: (tokens φ.code ++ [4*(n+1)+11,4*n+11]) := by
  change tokens ((φ.imp ⊥).all.imp ⊥).code = _
  rw [tokens_imp,tokens_all,tokens_imp,tokens_bot,tokens_bot]
  simp only [List.cons_append,List.append_assoc,List.nil_append]

/-- The first component records whether the next token is an arity. -/
def tick (s : Bool × ℕ) (a : ℕ) : Bool × ℕ :=
  (decide (a = 1), if a = 7 ∧ s.1 = false then s.2 + 1 else s.2)

theorem prim_tick : Primrec₂ tick := by
  open Primrec in
    exact ((Primrec.eq.comp snd (const 1)).decide.pair
      (Primrec.ite ((Primrec.eq.comp snd (const 7)).and
        (Primrec.eq.comp (fst.comp fst) (const false)))
        (succ.comp (snd.comp fst)) (snd.comp fst))).to₂

def count (x : ℕ) := ((tokens x).foldl tick (false,0)).2

theorem prim_count : Primrec count :=
  Primrec.snd.comp (Primrec.list_foldl (h := fun _ p => tick p.1 p.2)
    prim_tokens (.const (false,0))
    (prim_tick.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂)

/-- Count all quantifiers, adding the counts on the two sides of an implication. -/
def binders : ∀ {n : ℕ}, Form n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => binders φ + binders ψ
  | _, .all φ => binders φ + 1

private theorem tick_var (n i j : ℕ) :
    tick (false,j) (variableCode n i) = (false,j) := by
  have one : variableCode n i ≠ 1 := by unfold variableCode; omega
  have seven : variableCode n i ≠ 7 := by unfold variableCode; omega
  simp [tick,one,seven]

theorem scan (φ : Form n) (j : ℕ) :
    (tokens φ.code).foldl tick (false,j) = (false,j + binders φ) := by
  induction φ generalizing j with
  | @falsum n =>
    change (tokens (⊥ : Form n).code).foldl tick _ = (false,j+0)
    have a : 4*n+11 ≠ 1 := by omega
    have b : 4*n+11 ≠ 7 := by omega
    simp [tokens_bot,tick,a,b]
  | equal a b =>
    obtain ⟨i,rfl⟩ := term_var a
    obtain ⟨k,rfl⟩ := term_var b
    simp only [code_equal,equalCode,tokens,Nat.unpair_pair,ofNat_encode,List.foldl_cons,
      tick_var,List.foldl_nil,binders,Nat.add_zero]
  | @rel n k R ts =>
    change Rel k at R
    cases R
    obtain ⟨i,k,rfl⟩ := tuple_var ts
    change (tokens (GraphValidity.edge i k).code).foldl tick _ = (false,j+0)
    have ar : tick (true,j) (2 * (2 * n + 1) + 1) = (false,j) := by
      simp [tick]
    simp only [code_edge,edgeCode,tokens,Nat.unpair_pair,ofNat_encode,List.foldl_cons,
      show tick (false,j) 1 = (true,j) from rfl,ar,tick_var,List.foldl_nil,Nat.add_zero]
  | imp φ ψ ih ik =>
    rw [tokens_imp,List.foldl_cons,show tick (false,j) 3 = (false,j) from rfl,
      List.foldl_append,ih,ik,binders,Nat.add_assoc]
  | all φ ih =>
    rw [tokens_all,List.foldl_cons,show tick (false,j) 7 = (false,j+1) from rfl,ih,binders]
    congr 1
    omega

theorem count_code (φ : Form n) : count φ.code = binders φ := by
  simp only [count,scan,Nat.zero_add]

theorem count_ex (φ : Form (n+1)) : count φ.ex.code = count φ.code + 1 := by
  rw [count_code,count_code]
  rfl

theorem count_zero_iff (φ : Form n) : count φ.code = 0 ↔ φ.IsQF := by
  rw [count_code]
  induction φ with
  | falsum => exact iff_of_true rfl .falsum
  | equal a b => exact iff_of_true rfl (.of_isAtomic (.equal _ _))
  | rel R ts => exact iff_of_true rfl (.of_isAtomic (.rel _ _))
  | imp φ ψ ih ik => rw [binders,Nat.add_eq_zero_iff,ih,ik,BoundedFormula.isQF_imp_iff]
  | all φ _ => exact iff_of_false (Nat.succ_ne_zero _) (BoundedFormula.not_all_isQF φ)

/-- Count only the initial consecutive universal binders. -/
def leading (x : ℕ) := ((tokens x).takeWhile (· == 7)).length

theorem prim_leading : Primrec leading :=
  Primrec.list_length.comp ((Primrec.list_takeWhile
    (Primrec.beq.comp Primrec.id (.const 7))).comp prim_tokens)

theorem leading_all (φ : Form (n+1)) : leading φ.all.code = leading φ.code + 1 := by
  simp [leading,tokens_all]

theorem leading_ex {φ : Form n} (h : φ.IsExistential) : leading φ.code = 0 := by
  cases h with
  | ex => simp [leading,tokens_ex]
  | of_isQF h =>
    cases h with
    | falsum =>
      change leading (⊥ : Form n).code = 0
      simp [leading,tokens_bot]
    | imp => simp [leading,tokens_imp]
    | of_isAtomic a =>
      cases a with
      | equal a b =>
        obtain ⟨i,rfl⟩ := term_var a
        obtain ⟨k,rfl⟩ := term_var b
        have ne : variableCode n i ≠ 7 := by unfold variableCode; omega
        change leading (BoundedFormula.equal (GraphValidity.var i) (GraphValidity.var k)).code = 0
        rw [code_equal]
        simp [leading,tokens,equalCode,ne]
      | @rel k R ts =>
        change Rel k at R
        cases R
        obtain ⟨i,k,rfl⟩ := tuple_var ts
        change leading (GraphValidity.edge i k).code = 0
        simp [leading,code_edge,tokens,edgeCode]

end VCSimpler.FO.EffectivePrenex.Scan
