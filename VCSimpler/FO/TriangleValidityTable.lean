module

public import VCSimpler.FO.TriangleValidityCompact
public import VCSimpler.FO.TriangleEffectiveSearchGraph

/-! # Local truth tables for the language with a single binary relation

An environment is a stack of indices, extended by pairing. The witness
address for a failed universal exceeds every stack entry. Equality on the
indices can be nontrivial, so that finite structures are included.
-/

@[expose] public section

namespace VCSimpler.FO.GraphValidity

open FirstOrder FirstOrder.Language HubFormulas
open scoped EffectiveSearch.Graph

abbrev Form (n : ℕ) := lang.BoundedFormula Empty n

def pop (e k : ℕ) : ℕ := Nat.rec e (fun _ x => x.unpair.1) k

def slot (e n i : ℕ) : ℕ := (pop e (n - (i + 1))).unpair.2

theorem slot_le (e n i : ℕ) : slot e n i ≤ e := by
  have h (k : ℕ) : pop e k ≤ e := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (Nat.unpair_left_le _).trans ih
  exact (Nat.unpair_right_le _).trans (h _)

def env {M : Type} (g : ℕ → M) (e n : ℕ) : Fin n → M := fun i => g (slot e n i)

theorem env_pair {M : Type} (g : ℕ → M) (e n x : ℕ) :
    env g (Nat.pair e x) (n + 1) = Fin.snoc (env g e n) (g x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [env, slot, pop]
  · rw [Fin.snoc_castSucc]
    have h : n + 1 - (j.val + 1) = (n - (j.val + 1)) + 1 := by omega
    have pop_pair (k : ℕ) : pop (Nat.pair e x) (k + 1) = pop e k := by
      induction k with
      | zero => simp [pop]
      | succ k ih => exact congrArg (fun m : ℕ => m.unpair.1) ih
    simp only [env, slot, Fin.val_castSucc, h, pop_pair]

def witness (c e : ℕ) := Nat.pair c e + 1

def cell (u : Table) (tag x y : ℕ) : Prop := u (Nat.pair tag (Nat.pair x y)) = true

abbrev same (u : Table) := cell u 0
abbrev link (u : Table) := cell u 1
abbrev sat (u : Table) := cell u 2

variable {n : ℕ}

def var (i : Fin n) : lang.Term (Empty ⊕ Fin n) := .var (.inr i)

def edge (i j : Fin n) : Form n := .rel adj ![var i, var j]

/-- Every variable in a graph formula without free variables is a bound variable. -/
theorem term_var (t : lang.Term (Empty ⊕ Fin n)) : ∃ i, t = var i := by
  cases t with
  | var i => cases i with
    | inl x => exact x.elim
    | inr i => exact ⟨i, rfl⟩
  | func f _ => exact nomatch f

theorem tuple_var (ts : Fin 2 → lang.Term (Empty ⊕ Fin n)) :
    ∃ i j, ts = ![var i, var j] := by
  obtain ⟨i, hi⟩ := term_var (ts 0)
  obtain ⟨j, hj⟩ := term_var (ts 1)
  refine ⟨i, j, ?_⟩
  funext k
  fin_cases k
  · exact hi
  · exact hj

/-- Local Tarski conditions. The two directions for the universal quantifier
are separate finitary tests. -/
structure Rules (u : Table) : Prop where
  refl : ∀ i, same u i i
  symm : ∀ i j, same u i j → same u j i
  trans : ∀ i j k, same u i j → same u j k → same u i k
  respect : ∀ i j k l, same u i k → same u j l → (link u i j ↔ link u k l)
  bot : ∀ n e, ¬sat u (⊥ : Form n).code e
  eq : ∀ {n} (i j : Fin n) e, sat u (BoundedFormula.equal (var i) (var j)).code e ↔
    same u (slot e n i) (slot e n j)
  rel : ∀ {n} (i j : Fin n) e, sat u (edge i j).code e ↔ link u (slot e n i) (slot e n j)
  imp : ∀ {n} (φ ψ : Form n) e, sat u (φ.imp ψ).code e ↔ (sat u φ.code e → sat u ψ.code e)
  inst : ∀ {n} (φ : Form (n+1)) e x, sat u φ.all.code e → sat u φ.code (Nat.pair e x)
  fail : ∀ {n} (φ : Form (n+1)) e,
    sat u φ.code (Nat.pair e (witness φ.code e)) → sat u φ.all.code e

namespace Rules

variable {u : Table} (r : Rules u)

def setoid (r : Rules u) : Setoid ℕ :=
  ⟨same u, r.refl, r.symm _ _, r.trans _ _ _⟩

@[instance_reducible]
def structureOf (r : Rules u) : lang.Structure (Quotient r.setoid) where
  funMap f := nomatch f
  RelMap | .adj => fun xs =>
    Quotient.lift₂ (link u) (fun i j k l hi hj => propext (r.respect i j k l hi hj)) (xs 0) (xs 1)

theorem truth (r : Rules u) (φ : Form n) (e : ℕ) :
    letI := r.structureOf
    sat u φ.code e ↔ φ.Realize default (env (Quotient.mk r.setoid) e n) := by
  let _ := r.structureOf
  induction φ generalizing e with
  | falsum => exact iff_of_false (r.bot _ _) id
  | @equal m s t =>
    obtain ⟨i, rfl⟩ := term_var s
    obtain ⟨j, rfl⟩ := term_var t
    refine (r.eq i j e).trans ?_
    change _ ↔ Quotient.mk r.setoid (slot e m i) = Quotient.mk r.setoid (slot e m j)
    exact ⟨Quotient.sound (s := r.setoid), Quotient.exact (s := r.setoid)⟩
  | @rel m n R ts =>
    change Rel n at R
    cases R
    obtain ⟨i, j, rfl⟩ := tuple_var ts
    exact r.rel i j e
  | imp φ ψ ih ik => exact (r.imp φ ψ e).trans (imp_congr (ih e) (ik e))
  | @all m φ ih =>
    rw [BoundedFormula.realize_all]
    constructor
    · intro h x
      induction x using Quotient.inductionOn with
      | _ k =>
        have hx := (ih _).mp (r.inst φ e k h)
        rwa [env_pair] at hx
    · intro h
      apply r.fail φ e
      apply (ih _).mpr
      rw [env_pair]
      exact h _

theorem of_valid (r : Rules u) (φ : lang.Sentence) (hv : (∅ : lang.Theory) ⊨ᵇ φ) :
    sat u φ.code 0 := by
  let _ := r.structureOf
  apply (r.truth φ 0).mpr
  have hs := hv.realize_sentence (Quotient r.setoid)
  unfold Sentence.Realize Formula.Realize at hs
  convert hs using 1

end Rules

end VCSimpler.FO.GraphValidity
