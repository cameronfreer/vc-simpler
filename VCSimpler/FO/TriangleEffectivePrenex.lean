module

public import VCSimpler.FO.TriangleEffectivePositiveAxioms
public import VCSimpler.FO.FirstOrderCounterexample

/-! # Enumerating the universal-existential consequences

The existence of a universal-existential presentation is a semantic input.
Given any enumeration of the consequences, intersect it with the range
of the syntactic generator below. The intersection axiomatizes the same
class, since it contains every axiom of the original presentation.
-/

@[expose] public section

namespace VCSimpler.FO.EffectivePrenex

open FirstOrder FirstOrder.Language HubFormulas GraphValidity EffectiveSearch TauCeti
open EffectivePositive (closeCode code_alls prim_closeCode)
open scoped EffectiveSearch.Graph

/-- Omit the quantifier instruction of the bounded-formula generator. -/
def matrix (p : Program) := generate (p.filter fun o => o.1 != 2)

theorem prim_matrix : Primrec matrix := by
  have f : Primrec fun p : Program => p.filter (fun o => o.1 != 2) := by
    apply (Primrec.listFilter (p := fun o : Op => o.1 ≠ 2)
      (Primrec.eq.comp .fst (.const 2)).not).of_eq
    intro p
    congr 1
  exact prim_generate.comp f

private def QF (x : ℕ) := ∃ n, ∃ φ : Form n, φ.IsQF ∧ φ.code = x

private theorem bot_qf (n : ℕ) : QF (FormulaCode.bot n) :=
  ⟨n, ⊥, .falsum, BoundedFormula.code_bot⟩

private theorem push_qf (o : Op) : QF (pushCode o) := by
  unfold pushCode
  dsimp only
  split
  · rename_i h
    let i : Fin o.2.1 := ⟨_, h.1⟩
    let j : Fin o.2.1 := ⟨_, h.2⟩
    split
    · exact ⟨_, .equal (var i) (var j), .of_isAtomic (.equal _ _), code_equal i j⟩
    · exact ⟨_, edge i j, .of_isAtomic (.rel _ _), code_edge i j⟩
  · exact bot_qf _

private theorem top_qf {s : List ℕ} (hs : ∀ x ∈ s, QF x) : QF (topCode s) := by
  cases s with
  | nil => exact bot_qf _
  | cons x _ => exact hs x List.mem_cons_self

private theorem matrix_qf (p : Program) : QF (matrix p) := by
  apply top_qf
  induction p with
  | nil => simp
  | cons o p ih =>
    by_cases h : o.1 = 2
    · simpa only [List.filter_cons, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] using ih
    let s := (p.filter fun t => t.1 != 2).foldr step []
    have ht : ∀ x ∈ s.tail, QF x := fun x hx => ih x (List.mem_of_mem_tail hx)
    simp only [List.filter_cons, bne_iff_ne, h, ne_eq, not_false_eq_true, ↓reduceIte,
      List.foldr_cons, step]
    split
    · refine List.forall_mem_cons.mpr ⟨?_, fun x hx => ht x (List.mem_of_mem_tail hx)⟩
      obtain ⟨n, φ, hf, e⟩ := top_qf ih
      obtain ⟨m, ψ, hg, d⟩ := top_qf ht
      change QF (if arity (topCode s) = arity (topCode s.tail) then
        FormulaCode.imp (topCode s) (topCode s.tail) else FormulaCode.bot 0)
      change φ.code = topCode s at e
      rw [← e, ← d, arity_code, arity_code]
      split
      · subst m
        exact ⟨_, φ.imp ψ, hf.imp hg, BoundedFormula.code_imp _ _⟩
      · exact bot_qf _
    · exact List.forall_mem_cons.mpr ⟨push_qf o, ih⟩

private theorem compile {n : ℕ} {φ : Form n} (h : φ.IsQF) :
    ∃ p : Program, ∀ s, (p.filter fun o => o.1 != 2).foldr step s = φ.code :: s := by
  induction h with
  | falsum =>
    refine ⟨[(0, n, n, n)], fun s => ?_⟩
    change _ = (⊥ : Form n).code :: s
    simp [List.filter_cons, step, pushCode, BoundedFormula.code_bot]
  | of_isAtomic a =>
    cases a with
    | equal a b =>
      obtain ⟨i, rfl⟩ := term_var a
      obtain ⟨j, rfl⟩ := term_var b
      exact ⟨[(0, n, i, j)], fun s => by
        simp [List.filter_cons, step, pushCode]
        exact (code_equal i j).symm⟩
    | @rel k R ts =>
      change Rel k at R
      cases R
      obtain ⟨i, j, rfl⟩ := tuple_var ts
      change ∃ p : Program, ∀ s, (p.filter fun o => o.1 != 2).foldr step s =
        (GraphValidity.edge i j).code :: s
      exact ⟨[(1, n, i, j)], fun s => by simp [List.filter_cons, step, pushCode, code_edge]⟩
  | imp _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    exact ⟨(3, 0, 0, 0) :: (p ++ q), fun s => by
      simp [List.foldr_append, hp, hq, step, topCode, BoundedFormula.code_imp]⟩

/-- Choose how many of the matrix variables are existentially bound. -/
def prefixCode (u : Program × ℕ) : ℕ :=
  closeCode (FormulaCode.ex^[min u.2 (arity (matrix u.1))] (matrix u.1))

theorem prim_prefixCode : Primrec prefixCode :=
  let a := prim_matrix.comp (Primrec.fst (β := ℕ))
  prim_closeCode.comp (Primrec.nat_iterate (h := fun _ => FormulaCode.ex)
    (Primrec.nat_min.comp .snd (prim_arity.comp a)) a (FormulaCode.primrec_ex.comp .snd).to₂)

def Shape (σ : lang.Sentence) : Prop :=
  ∃ n, ∃ φ : Form n, φ.IsExistential ∧ σ = φ.alls

private theorem bind_sound (d : ℕ) {n : ℕ} (h : d ≤ n) {φ : Form n} (hp : φ.IsExistential) :
    ∃ m, ∃ ψ : Form m, ψ.IsExistential ∧ ψ.code = FormulaCode.ex^[d] φ.code := by
  induction d generalizing n with
  | zero => exact ⟨_, φ, hp, rfl⟩
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply, ← BoundedFormula.code_ex]
      exact ih (Nat.le_of_succ_le_succ h) hp.ex

private theorem bind_complete {n : ℕ} {φ : Form n} (h : φ.IsExistential) :
    ∃ p d, n + d = arity (matrix p) ∧ FormulaCode.ex^[d] (matrix p) = φ.code := by
  induction h with
  | of_isQF h =>
    obtain ⟨p, hp⟩ := compile h
    exact ⟨p, 0, by simp [matrix, generate, hp, topCode]⟩
  | @ex m φ _ ih =>
    obtain ⟨p, d, e, f⟩ := ih
    exact ⟨p, d + 1, by omega, by rw [Function.iterate_succ_apply', f, BoundedFormula.code_ex]⟩

theorem range_prefixCode (x : ℕ) :
    (∃ u, prefixCode u = x) ↔ ∃ σ : lang.Sentence, Shape σ ∧ σ.code = x := by
  constructor
  · rintro ⟨⟨p, d⟩, rfl⟩
    obtain ⟨n, φ, hf, he⟩ := matrix_qf p
    obtain ⟨m, ψ, hg, e⟩ := bind_sound (min d n) (min_le_right _ _) hf.isExistential
    exact ⟨ψ.alls, ⟨_, ψ, hg, rfl⟩, by simp [prefixCode, ← he, code_alls, e]⟩
  · rintro ⟨_, ⟨_, φ, h, rfl⟩, rfl⟩
    obtain ⟨p, d, e, f⟩ := bind_complete h
    exact ⟨(p, d), by simp [prefixCode, min_eq_left (show d ≤ arity (matrix p) by omega),
      f, code_alls]⟩

/-- The universal-existential consequences of a theory of graphs. -/
def fragment (T : lang.Theory) : lang.Theory := {σ | Shape σ ∧ T ⊨ᵇ σ}

theorem re_fragment {T : lang.Theory} (h : REPred (consequences T)) :
    REPred (axiomCodes (fragment T)) := by
  apply (prim_prefixCode.to_comp.rePred_mem_range.and h).of_eq
  intro x
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨σ, hs, rfl⟩ := (range_prefixCode x).mp u
    exact ⟨σ, ⟨hs, (consequences_code σ).mp h⟩, rfl⟩
  · rintro ⟨σ, ⟨hs, h⟩, rfl⟩
    exact ⟨(range_prefixCode _).mpr ⟨σ, hs, rfl⟩, (consequences_code σ).mpr h⟩

open Auxiliary (graphTheory prenexGraphTheory prenexGraphTheory_iff
  prenexGraphTheory_forall_exists graphTheory_isComplete graphTheory_re_of_presentation)

theorem model_fragment_iff (M : Type) [lang.Structure M] :
    M ⊨ fragment graphTheory ↔ M ⊨ graphTheory := by
  constructor
  · intro h
    apply (prenexGraphTheory_iff M).mp
    refine prenexGraphTheory.model_iff.mpr fun σ hs => ((fragment graphTheory).model_iff.mp h) σ ?_
    refine ⟨prenexGraphTheory_forall_exists hs, Theory.models_sentence_iff.mpr fun N => ?_⟩
    exact prenexGraphTheory.model_iff.mp ((prenexGraphTheory_iff N).mpr N.is_model) σ hs
  · intro h
    have : Infinite M := (Auxiliary.graphTheory_diameter M h).1
    let := Infinite.nonempty M
    exact (fragment graphTheory).model_iff.mpr fun σ hs => hs.2.realize_sentence M

/-- A single remaining effectiveness hypothesis implies both computational
claims about the graph theory, without computing a prenex translation. -/
theorem effective_of_presentation {U : lang.Theory}
    (same : ∀ (M : Type) [lang.Structure M] [Nonempty M], M ⊨ U ↔ M ⊨ graphTheory)
    (enumerable : REPred (axiomCodes U)) :
    ComputablePred (consequences graphTheory) ∧
    ∃ A : lang.Theory, REPred (axiomCodes A) ∧
      (∀ ⦃σ⦄, σ ∈ A → Shape σ) ∧
      ∀ (M : Type) [lang.Structure M], M ⊨ A ↔ M ⊨ graphTheory := by
  have h := graphTheory_re_of_presentation same enumerable
  exact ⟨computable_codes graphTheory_isComplete h prim_sentence.computablePred,
    fragment graphTheory, re_fragment h, fun _ hs => hs.1, model_fragment_iff⟩

end VCSimpler.FO.EffectivePrenex
