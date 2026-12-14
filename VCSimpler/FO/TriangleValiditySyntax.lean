module

public import VCSimpler.FO.TriangleValidityTable

/-! # Enumerating the bounded formulas of the adjacency language

Stack instructions operate directly on the formula codes used by TauCeti.
Ill-typed instructions produce falsum, so every output is well formed.
-/

@[expose] public section

namespace VCSimpler.FO.GraphValidity

open FirstOrder FirstOrder.Language HubFormulas TauCeti Encodable
open scoped EffectiveSearch.Graph

def variableCode (n i : ℕ) := 2 * Nat.pair n (encode [2 * (2 * i + 1)])

def equalCode (n i j : ℕ) := Nat.pair n (encode [variableCode n i, variableCode n j])

def edgeCode (n i j : ℕ) :=
  Nat.pair n (encode [1, 2 * (2 * n + 1) + 1, variableCode n i, variableCode n j])

theorem code_equal {n : ℕ} (i j : Fin n) :
    (BoundedFormula.equal (var i) (var j)).code = equalCode n i j := by
  simp [BoundedFormula.code_def, BoundedFormula.listEncode, equalCode, variableCode]
  exact ⟨rfl, rfl⟩

theorem code_edge {n : ℕ} (i j : Fin n) :
    (edge i j).code = edgeCode n i j := by
  simp [BoundedFormula.code_def, BoundedFormula.listEncode, edge, edgeCode, variableCode,
    List.finRange_succ]
  exact ⟨rfl, rfl, rfl⟩

section
variable {α : Type} [Primcodable α] {n i j : α → ℕ}

theorem prim_variable (hn : Primrec n) (hi : Primrec i) :
    Primrec fun a => variableCode (n a) (i a) :=
  Primrec.nat_mul.comp (.const 2) (Primrec₂.natPair.comp hn (Primrec.encode.comp
    (Primrec.list_cons.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) hi))) (.const []))))

theorem prim_equal (hn : Primrec n) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => equalCode (n a) (i a) (j a) :=
  Primrec₂.natPair.comp hn (Primrec.encode.comp (Primrec.list_cons.comp (prim_variable hn hi)
    (Primrec.list_cons.comp (prim_variable hn hj) (.const []))))

theorem prim_edge (hn : Primrec n) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => edgeCode (n a) (i a) (j a) :=
  Primrec₂.natPair.comp hn (Primrec.encode.comp (Primrec.list_cons.comp (.const 1)
    (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) hn))))
      (Primrec.list_cons.comp (prim_variable hn hi)
        (Primrec.list_cons.comp (prim_variable hn hj) (.const []))))))
end

abbrev Op := ℕ × ℕ × ℕ × ℕ
abbrev Program := List Op

def arity (x : ℕ) := x.unpair.1

theorem prim_arity : Primrec arity := Primrec.fst.comp Primrec.unpair

@[simp] theorem arity_code {n : ℕ} (φ : Form n) : arity φ.code = n :=
  BoundedFormula.unpair_code_fst φ

def topCode (s : List ℕ) := s.head?.getD (FormulaCode.bot 0)

def pushCode (o : Op) : ℕ :=
  let n := o.2.1
  let i := o.2.2.1
  let j := o.2.2.2
  if i < n ∧ j < n then
    if o.1 = 0 then equalCode n i j else edgeCode n i j
  else FormulaCode.bot n

def step (o : Op) (s : List ℕ) : List ℕ :=
  let a := topCode s
  let b := topCode s.tail
  if o.1 = 2 then
    (if arity a = 0 then FormulaCode.bot 0 else FormulaCode.all a) :: s.tail
  else if o.1 = 3 then
    (if arity a = arity b then FormulaCode.imp a b else FormulaCode.bot 0) :: s.tail.tail
  else pushCode o :: s

def generate (p : Program) := topCode (p.foldr step [])

private theorem prim_topCode : Primrec topCode :=
  Primrec.option_getD.comp Primrec.list_head? (.const _)

private theorem prim_pushCode : Primrec pushCode := by
  have n : Primrec fun o : Op => o.2.1 := Primrec.fst.comp .snd
  have i : Primrec fun o : Op => o.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have j : Primrec fun o : Op => o.2.2.2 := Primrec.snd.comp (Primrec.snd.comp .snd)
  exact Primrec.ite ((Primrec.nat_lt.comp i n).and (Primrec.nat_lt.comp j n))
    (Primrec.ite (Primrec.eq.comp .fst (.const 0)) (prim_equal n i j) (prim_edge n i j))
    (FormulaCode.primrec_bot.comp n)

private theorem prim_step : Primrec₂ step := by
  have a : Primrec fun p : Op × List ℕ => topCode p.2 := prim_topCode.comp .snd
  have b : Primrec fun p : Op × List ℕ => topCode p.2.tail :=
    prim_topCode.comp (Primrec.list_tail.comp .snd)
  have tag : Primrec fun p : Op × List ℕ => p.1.1 := Primrec.fst.comp .fst
  exact Primrec.ite (Primrec.eq.comp tag (.const 2))
    (Primrec.list_cons.comp (Primrec.ite (Primrec.eq.comp (prim_arity.comp a) (.const 0))
      (.const _) (FormulaCode.primrec_all.comp a)) (Primrec.list_tail.comp .snd))
    (Primrec.ite (Primrec.eq.comp tag (.const 3))
      (Primrec.list_cons.comp (Primrec.ite (Primrec.eq.comp (prim_arity.comp a) (prim_arity.comp b))
        (FormulaCode.primrec₂_imp.comp a b) (.const _))
        (Primrec.list_tail.comp (Primrec.list_tail.comp .snd)))
      (Primrec.list_cons.comp (prim_pushCode.comp .fst) .snd))

theorem prim_generate : Primrec generate :=
  prim_topCode.comp (Primrec.list_foldr (h := fun _ p => step p.1 p.2) Primrec.id (.const [])
    (prim_step.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂)

def Good (x : ℕ) : Prop := ∃ n, ∃ φ : Form n, φ.code = x

private theorem good_bot (n : ℕ) : Good (FormulaCode.bot n) :=
  ⟨n, ⊥, BoundedFormula.code_bot⟩

private theorem good_push (o : Op) : Good (pushCode o) := by
  unfold pushCode
  dsimp only
  split
  · rename_i h
    let i : Fin o.2.1 := ⟨_, h.1⟩
    let j : Fin o.2.1 := ⟨_, h.2⟩
    split
    · exact ⟨_, .equal (var i) (var j), code_equal i j⟩
    · exact ⟨_, edge i j, code_edge i j⟩
  · exact good_bot _

private theorem top_good {s : List ℕ} (h : ∀ x ∈ s, Good x) : Good (topCode s) := by
  cases s with
  | nil => exact good_bot _
  | cons a l => exact h a List.mem_cons_self

private theorem step_good (o : Op) (s : List ℕ) (h : ∀ x ∈ s, Good x) :
    ∀ x ∈ step o s, Good x := by
  have ht : ∀ x ∈ s.tail, Good x := fun x hx => h x (List.mem_of_mem_tail hx)
  have ha : Good (if arity (topCode s) = 0 then FormulaCode.bot 0
      else FormulaCode.all (topCode s)) := by
    obtain ⟨n, φ, he⟩ := top_good h
    rw [← he, arity_code]
    cases n with
    | zero => exact good_bot _
    | succ n => exact ⟨_, φ.all, by simp [BoundedFormula.code_all]⟩
  have hb : Good (if arity (topCode s) = arity (topCode s.tail) then
      FormulaCode.imp (topCode s) (topCode s.tail) else FormulaCode.bot 0) := by
    obtain ⟨n, φ, he⟩ := top_good h
    obtain ⟨m, ψ, hk⟩ := top_good ht
    rw [← he, ← hk, arity_code, arity_code]
    split
    · subst m
      exact ⟨_, φ.imp ψ, BoundedFormula.code_imp _ _⟩
    · exact good_bot _
  unfold step
  dsimp only
  split
  · exact List.forall_mem_cons.mpr ⟨ha, ht⟩
  split
  · exact List.forall_mem_cons.mpr ⟨hb, fun x hx => ht x (List.mem_of_mem_tail hx)⟩
  · exact List.forall_mem_cons.mpr ⟨good_push o, h⟩

theorem generate_good (p : Program) : Good (generate p) := by
  apply top_good
  induction p with
  | nil => simp
  | cons o p ih => exact step_good o _ ih

/-- A program with at most `m` instructions and operands at most `b`. -/
def Bounded (p : Program) (m b : ℕ) : Prop :=
  p.length ≤ m ∧ ∀ o ∈ p, o.1 ≤ 3 ∧ o.2.1 ≤ b ∧ o.2.2.1 ≤ b ∧ o.2.2.2 ≤ b

private theorem compile {n : ℕ} (φ : Form n) :
    ∃ p : Program, (∀ s, p.foldr step s = φ.code :: s) ∧
      Bounded p φ.listEncode.length (n + φ.listEncode.length) := by
  induction φ with
  | @falsum n =>
    refine ⟨[(0, n, n, n)], fun s => ?_, ?_⟩
    · change _ = (⊥ : Form n).code :: s
      simp [step, pushCode, BoundedFormula.code_bot]
    · simp [Bounded, BoundedFormula.listEncode]
  | @equal n a b =>
    obtain ⟨i, rfl⟩ := term_var a
    obtain ⟨j, rfl⟩ := term_var b
    refine ⟨[(0, n, i, j)], fun s => by simp [step, pushCode, code_equal], ?_⟩
    simp [Bounded, BoundedFormula.listEncode]
    omega
  | @rel n k R ts =>
    change Rel k at R
    cases R
    obtain ⟨i, j, rfl⟩ := tuple_var ts
    refine ⟨[(1, n, i, j)], fun s => ?_, ?_⟩
    · change _ = (edge i j).code :: s
      simp [step, pushCode, code_edge]
    · simp [Bounded, BoundedFormula.listEncode]
      omega
  | imp φ ψ ih ik =>
    obtain ⟨p, hp, hlen, hbound⟩ := ih
    obtain ⟨q, hq, klen, kbound⟩ := ik
    refine ⟨(3, 0, 0, 0) :: (p ++ q), fun s => by
      simp [List.foldr_append, hp, hq, step, topCode, BoundedFormula.code_imp], ?_⟩
    simp only [Bounded, BoundedFormula.listEncode, List.length_append, List.length_cons]
    refine ⟨by omega, ?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | h
    · simp
    rcases List.mem_append.mp h with h | h
    · have := hbound o h
      omega
    · have := kbound o h
      omega
  | all φ ih =>
    obtain ⟨p, hp, hlen, hbound⟩ := ih
    refine ⟨(2, 0, 0, 0) :: p, fun s => by
      simp [hp, step, topCode, BoundedFormula.code_all], ?_⟩
    simp only [Bounded, BoundedFormula.listEncode, List.length_cons]
    refine ⟨by omega, ?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | h
    · simp
    have := hbound o h
    omega

theorem generate_bounded {n : ℕ} (φ : Form n) :
    ∃ p, generate p = φ.code ∧ Bounded p φ.code φ.code := by
  obtain ⟨p, hp, hl, hb⟩ := compile φ
  have hsum : n + φ.listEncode.length ≤ φ.code :=
    (Nat.add_le_add_left (Encodable.length_le_encode _) n).trans (by
      simpa using Nat.unpair_add_le φ.code)
  refine ⟨p, by simp [generate, hp, topCode], by omega, ?_⟩
  intro o ho
  have := hb o ho
  omega

theorem generate_surjective {n : ℕ} (φ : Form n) : ∃ p, generate p = φ.code := by
  obtain ⟨p, hp, _⟩ := generate_bounded φ
  exact ⟨p, hp⟩

theorem re_sentence : REPred fun x => ∃ φ : lang.Sentence, φ.code = x := by
  have h : REPred fun p : ℕ × Program => generate p.2 = p.1 ∧ arity p.1 = 0 :=
    ((Primrec.eq.comp (prim_generate.comp .snd) .fst).and
      (Primrec.eq.comp (prim_arity.comp .fst) (.const 0))).computablePred.to_re
  apply (REPred.exists h).of_eq
  intro x
  change (∃ p, generate p = x ∧ arity x = 0) ↔ _
  constructor
  · rintro ⟨p, rfl, h0⟩
    obtain ⟨n, φ, he⟩ := generate_good p
    rw [← he, arity_code] at h0
    subst n
    exact ⟨φ, he⟩
  · rintro ⟨φ, rfl⟩
    obtain ⟨p, hp⟩ := generate_surjective φ
    exact ⟨p, hp, arity_code _⟩

end VCSimpler.FO.GraphValidity
