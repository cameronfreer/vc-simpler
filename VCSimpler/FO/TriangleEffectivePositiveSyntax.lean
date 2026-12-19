module

public import VCSimpler.FO.TriangleValiditySyntax
public import VCSimpler.FO.TrianglePositiveStrict
import TauCeti.ModelTheory.Complexity

/-! # Enumerating strict existential positive graph formulas

The stack builds quantifier-free matrices using equality, adjacency,
conjunction and disjunction. At output, the excess variables are bound
existentially. Malformed instructions give a genuine equality atom.
-/

@[expose] public section

namespace VCSimpler.FO.EffectivePositive

open FirstOrder FirstOrder.Language TauCeti GraphValidity
open TriangleGraph (IsPositive)
open scoped EffectiveSearch.Graph

/-- A code of a positive quantifier-free matrix, including its arity. -/
def Matrix (c : ℕ) : Prop :=
  ∃ n, ∃ φ : Form n, IsPositive φ ∧ φ.IsQF ∧ φ.code = c

def dummy : ℕ := equalCode 1 0 0

private theorem dummy_matrix : Matrix dummy :=
  ⟨1, .equal (var 0) (var 0), .atomic (.equal _ _), (.equal _ _ : BoundedFormula.IsAtomic
    (BoundedFormula.equal (var (0 : Fin 1)) (var 0))).isQF, code_equal 0 0⟩

def peek (s : List ℕ) : ℕ := s.head?.getD dummy

def atom (o : Op) : ℕ :=
  let n := o.2.1
  let i := o.2.2.1
  let j := o.2.2.2
  if i < n ∧ j < n then
    if o.1 = 0 then equalCode n i j else edgeCode n i j
  else dummy

/-- Tags two and three combine the top two entries. Other tags push atoms. -/
def runOp (o : Op) (s : List ℕ) : List ℕ :=
  let a := peek s
  let b := peek s.tail
  if o.1 = 2 ∨ o.1 = 3 then
    (if arity a = arity b then
      if o.1 = 2 then FormulaCode.inf a b else FormulaCode.sup a b
    else dummy) :: s.tail.tail
  else atom o :: s

def matrix (p : Program) : ℕ := peek (p.foldr runOp [])

private theorem prim_peek : Primrec peek :=
  Primrec.option_getD.comp Primrec.list_head? (.const _)

private theorem prim_atom : Primrec atom := by
  have n : Primrec fun o : Op => o.2.1 := Primrec.fst.comp .snd
  have i : Primrec fun o : Op => o.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have j : Primrec fun o : Op => o.2.2.2 := Primrec.snd.comp (Primrec.snd.comp .snd)
  exact Primrec.ite ((Primrec.nat_lt.comp i n).and (Primrec.nat_lt.comp j n))
    (Primrec.ite (Primrec.eq.comp .fst (.const 0)) (prim_equal n i j) (prim_edge n i j))
    (.const dummy)

private theorem prim_runOp : Primrec₂ runOp := by
  have a : Primrec fun p : Op × List ℕ => peek p.2 := prim_peek.comp .snd
  have b : Primrec fun p : Op × List ℕ => peek p.2.tail :=
    prim_peek.comp (Primrec.list_tail.comp .snd)
  have tag : Primrec fun p : Op × List ℕ => p.1.1 := Primrec.fst.comp .fst
  have two := Primrec.eq.comp tag (Primrec.const 2)
  exact Primrec.ite (two.or (Primrec.eq.comp tag (.const 3)))
    (Primrec.list_cons.comp
      (Primrec.ite (Primrec.eq.comp (prim_arity.comp a) (prim_arity.comp b))
        (Primrec.ite two (FormulaCode.primrec₂_inf.comp a b) (FormulaCode.primrec₂_sup.comp a b))
        (.const dummy))
      (Primrec.list_tail.comp (Primrec.list_tail.comp .snd)))
    (Primrec.list_cons.comp (prim_atom.comp .fst) .snd)

theorem prim_matrix : Primrec matrix :=
  prim_peek.comp (Primrec.list_foldr (h := fun _ p => runOp p.1 p.2) Primrec.id (.const [])
    (prim_runOp.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂)

private theorem atom_matrix (o : Op) : Matrix (atom o) := by
  unfold atom
  dsimp only
  split
  · rename_i h
    let i : Fin o.2.1 := ⟨_, h.1⟩
    let j : Fin o.2.1 := ⟨_, h.2⟩
    split
    · have he : (BoundedFormula.equal (var i) (var j)).IsAtomic := .equal _ _
      exact ⟨_, _, .atomic he, he.isQF, code_equal i j⟩
    · have he : (edge i j).IsAtomic := .rel _ _
      exact ⟨_, _, .atomic he, he.isQF, code_edge i j⟩
  · exact dummy_matrix

private theorem peek_matrix {s : List ℕ} (hs : ∀ x ∈ s, Matrix x) : Matrix (peek s) := by
  cases s with
  | nil => exact dummy_matrix
  | cons a _ => exact hs a List.mem_cons_self

private theorem runOp_matrix (o : Op) (s : List ℕ) (hs : ∀ x ∈ s, Matrix x) :
    ∀ x ∈ runOp o s, Matrix x := by
  have ht : ∀ x ∈ s.tail, Matrix x := fun x hx => hs x (List.mem_of_mem_tail hx)
  unfold runOp
  dsimp only
  split
  · refine List.forall_mem_cons.mpr ⟨?_, fun x hx => ht x (List.mem_of_mem_tail hx)⟩
    obtain ⟨n, φ, hp, hq, hφ⟩ := peek_matrix hs
    obtain ⟨m, ψ, kp, kq, hψ⟩ := peek_matrix ht
    rw [← hφ, ← hψ, arity_code, arity_code]
    split
    · subst m
      split
      · exact ⟨_, φ ⊓ ψ, hp.inf kp, hq.inf kq, BoundedFormula.code_inf _ _⟩
      · exact ⟨_, φ ⊔ ψ, hp.sup kp, hq.sup kq, BoundedFormula.code_sup _ _⟩
    · exact dummy_matrix
  · exact List.forall_mem_cons.mpr ⟨atom_matrix o, hs⟩

theorem matrix_sound (p : Program) : Matrix (matrix p) := by
  apply peek_matrix
  induction p with
  | nil => simp
  | cons o p ih => exact runOp_matrix o _ ih

private theorem compile {n : ℕ} {φ : Form n} (hp : IsPositive φ) (hq : φ.IsQF) :
    ∃ p : Program, ∀ s, p.foldr runOp s = φ.code :: s := by
  induction hp with
  | @atomic n φ ha =>
    cases ha with
    | equal a b =>
      obtain ⟨i, rfl⟩ := term_var a
      obtain ⟨j, rfl⟩ := term_var b
      change ∃ p : Program, ∀ s, p.foldr runOp s =
        (BoundedFormula.equal (var i) (var j)).code :: s
      exact ⟨[(0, n, i, j)], fun s => by simp [runOp, atom, code_equal]⟩
    | @rel k R ts =>
      change HubFormulas.Rel k at R
      cases R
      obtain ⟨i, j, rfl⟩ := tuple_var ts
      change ∃ p : Program, ∀ s, p.foldr runOp s = (edge i j).code :: s
      exact ⟨[(1, n, i, j)], fun s => by simp [runOp, atom, code_edge]⟩
  | inf _ _ ih ik =>
    obtain ⟨h, k⟩ := BoundedFormula.isQF_inf_iff.mp hq
    obtain ⟨p, hp⟩ := ih h
    obtain ⟨q, hq⟩ := ik k
    exact ⟨(2, 0, 0, 0) :: (p ++ q), fun s => by
      simp [List.foldr_append, hp, hq, runOp, peek, BoundedFormula.code_inf]⟩
  | sup _ _ ih ik =>
    obtain ⟨h, k⟩ := BoundedFormula.isQF_sup_iff.mp hq
    obtain ⟨p, hp⟩ := ih h
    obtain ⟨q, hq⟩ := ik k
    exact ⟨(3, 0, 0, 0) :: (p ++ q), fun s => by
      simp [List.foldr_append, hp, hq, runOp, peek, BoundedFormula.code_sup]⟩
  | ex _ _ => exact (BoundedFormula.not_ex_isQF _ hq).elim

theorem matrix_complete {n : ℕ} {φ : Form n} (hp : IsPositive φ) (hq : φ.IsQF) :
    ∃ p, matrix p = φ.code := by
  obtain ⟨p, h⟩ := compile hp hq
  exact ⟨p, by simp [matrix, h, peek]⟩

/-- The last variables of the matrix are witnesses. A matrix whose arity
is too small yields the existential closure of a reflexive equality. -/
def candidate (n : ℕ) (p : Program) : ℕ :=
  let c := matrix p
  if n ≤ arity c then FormulaCode.ex^[arity c - n] c
  else FormulaCode.ex (equalCode (n + 1) n n)

theorem prim_candidate : Primrec₂ candidate := by
  have m : Primrec fun x : ℕ × Program => matrix x.2 := prim_matrix.comp .snd
  have a := prim_arity.comp m
  exact Primrec.ite (Primrec.nat_le.comp .fst a)
    (Primrec.nat_iterate (h := fun _ => FormulaCode.ex)
      (Primrec.nat_sub.comp a .fst) m (FormulaCode.primrec_ex.comp .snd).to₂)
    (FormulaCode.primrec_ex.comp (prim_equal (Primrec.succ.comp .fst) .fst .fst))

private theorem iterated_sound (n d : ℕ) {φ : Form (n + d)}
    (hp : IsPositive φ) (he : φ.IsExistential) :
    ∃ ψ : Form n, IsPositive ψ ∧ ψ.IsExistential ∧ ψ.code = FormulaCode.ex^[d] φ.code := by
  induction d with
  | zero => exact ⟨φ, hp, he, rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply, ← BoundedFormula.code_ex]
    exact ih hp.ex he.ex

theorem candidate_sound (n : ℕ) (p : Program) :
    ∃ ψ : Form n, IsPositive ψ ∧ ψ.IsExistential ∧ ψ.code = candidate n p := by
  obtain ⟨m, φ, hp, hq, hc⟩ := matrix_sound p
  simp only [candidate, ← hc, arity_code]
  split
  · rename_i h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    exact iterated_sound n d hp hq.isExistential
  · let i := Fin.last n
    have h : (BoundedFormula.equal (var i) (var i)).IsAtomic := .equal _ _
    exact ⟨_, .ex (.atomic h), h.isExistential.ex,
      by rw [BoundedFormula.code_ex, code_equal]; rfl⟩

private theorem iterated_complete {n : ℕ} {φ : Form n} (hp : IsPositive φ)
    (he : φ.IsExistential) :
    ∃ p, n ≤ arity (matrix p) ∧
      FormulaCode.ex^[arity (matrix p) - n] (matrix p) = φ.code := by
  induction he with
  | of_isQF h =>
    obtain ⟨p, hc⟩ := matrix_complete hp h
    exact ⟨p, by simp [hc], by simp [hc]⟩
  | @ex m φ _ ih =>
    obtain ⟨p, hl, hc⟩ := ih hp.of_ex
    have hd : arity (matrix p) - m = (arity (matrix p) - (m + 1)) + 1 := by omega
    exact ⟨p, by omega, by
      rw [hd, Function.iterate_succ_apply', hc, BoundedFormula.code_ex]⟩

theorem candidate_complete {n : ℕ} {φ : Form n} (hp : IsPositive φ) (he : φ.IsExistential) :
    ∃ p, candidate n p = φ.code := by
  obtain ⟨p, hl, hc⟩ := iterated_complete hp he
  exact ⟨p, by simpa only [candidate, ite_eq_left hl] using hc⟩

/-- The enumeration is exact at every arity, including zero. -/
theorem range_candidate (n x : ℕ) :
    (∃ p, candidate n p = x) ↔
      ∃ φ : Form n, IsPositive φ ∧ φ.IsExistential ∧ φ.code = x := by
  constructor
  · rintro ⟨p, rfl⟩
    exact candidate_sound n p
  · rintro ⟨φ, hp, he, rfl⟩
    exact candidate_complete hp he

end VCSimpler.FO.EffectivePositive
