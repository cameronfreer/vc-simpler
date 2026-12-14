module

public import VCSimpler.FO.TriangleValiditySyntax
public import VCSimpler.FO.TriangleValidityWitness

/-! # Effective validity for one binary relation with equality

Every local condition on the candidate countermodel is a primitive recursive
test of finitely many bits. The two program arguments range over actual
bounded formulas. The conclusion code is checked separately for well-formedness.
-/

@[expose] public section

namespace VCSimpler.FO.GraphValidity

open FirstOrder FirstOrder.Language HubFormulas TauCeti EffectiveSearch
open scoped EffectiveSearch.Graph

/-- Query the equality, congruence and truth conditions on a single tuple
of natural numbers, also requiring that the proposed conclusion is false. -/
def check (c n i j k l e a b : ℕ) (u : Table) : Prop :=
  ¬sat u c 0 ∧
  same u i i ∧
  (same u i j → same u j i) ∧
  (same u i j → same u j k → same u i k) ∧
  (same u i k → same u j l → (link u i j ↔ link u k l)) ∧
  ¬sat u (FormulaCode.bot n) e ∧
  (i < n → j < n →
    (sat u (equalCode n i j) e ↔ same u (slot e n i) (slot e n j)) ∧
    (sat u (edgeCode n i j) e ↔ link u (slot e n i) (slot e n j))) ∧
  (arity a = arity b → (sat u (FormulaCode.imp a b) e ↔ (sat u a e → sat u b e))) ∧
  (arity a ≠ 0 →
    (sat u (FormulaCode.all a) e → sat u a (Nat.pair e i)) ∧
    (sat u a (Nat.pair e (witness a e)) → sat u (FormulaCode.all a) e))

abbrev Index := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Program × Program

def condition (p : ℕ × Index) (u : Table) : Prop :=
  let (c, n, i, j, k, l, e, x, y) := p
  check c n i j k l e (generate x) (generate y) u

theorem condition_iff (c : ℕ) (u : Table) :
    (∀ z, condition (c, z) u) ↔ Rules u ∧ ¬sat u c 0 := by
  constructor
  · intro h
    have t (n i j k l e : ℕ) (x y : Program) :
        check c n i j k l e (generate x) (generate y) u := h (n, i, j, k, l, e, x, y)
    refine ⟨?_, (t 0 0 0 0 0 0 [] []).1⟩
    constructor
    · exact fun i => (t 0 i 0 0 0 0 [] []).2.1
    · exact fun i j => (t 0 i j 0 0 0 [] []).2.2.1
    · exact fun i j k => (t 0 i j k 0 0 [] []).2.2.2.1
    · exact fun i j k l => (t 0 i j k l 0 [] []).2.2.2.2.1
    · intro n e
      rw [BoundedFormula.code_bot]
      exact (t n 0 0 0 0 e [] []).2.2.2.2.2.1
    · intro n i j e
      rw [code_equal]
      exact ((t n i j 0 0 e [] []).2.2.2.2.2.2.1 i.isLt j.isLt).1
    · intro n i j e
      rw [code_edge]
      exact ((t n i j 0 0 e [] []).2.2.2.2.2.2.1 i.isLt j.isLt).2
    · intro n φ ψ e
      obtain ⟨x, hx⟩ := generate_surjective φ
      obtain ⟨y, hy⟩ := generate_surjective ψ
      have hi := (t n 0 0 0 0 e x y).2.2.2.2.2.2.2.1
      rw [hx, hy, arity_code, arity_code] at hi
      rw [BoundedFormula.code_imp]
      exact hi rfl
    · intro n φ e i
      obtain ⟨x, hx⟩ := generate_surjective φ
      have ha := (t n i 0 0 0 e x []).2.2.2.2.2.2.2.2
      rw [hx, arity_code] at ha
      rw [BoundedFormula.code_all]
      exact (ha (Nat.succ_ne_zero _)).1
    · intro n φ e
      obtain ⟨x, hx⟩ := generate_surjective φ
      have ha := (t n 0 0 0 0 e x []).2.2.2.2.2.2.2.2
      rw [hx, arity_code] at ha
      rw [BoundedFormula.code_all]
      exact (ha (Nat.succ_ne_zero _)).2
  · rintro ⟨r, hn⟩ ⟨n, i, j, k, l, e, x, y⟩
    refine ⟨hn, r.refl i, r.symm i j, r.trans i j k, r.respect i j k l, ?_, ?_, ?_, ?_⟩
    · simpa only [BoundedFormula.code_bot] using r.bot n e
    · intro hi hj
      simpa only [code_equal, code_edge] using
        And.intro (r.eq (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ e) (r.rel (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ e)
    · obtain ⟨m, φ, hx⟩ := generate_good x
      obtain ⟨d, ψ, hy⟩ := generate_good y
      rw [← hx, ← hy, arity_code, arity_code]
      intro he
      subst d
      simpa only [BoundedFormula.code_imp] using r.imp φ ψ e
    · obtain ⟨m, φ, hx⟩ := generate_good x
      rw [← hx, arity_code]
      intro hm
      cases m with
      | zero => exact (hm rfl).elim
      | succ m =>
        simpa only [BoundedFormula.code_all] using And.intro (r.inst φ e i) (r.fail φ e)

section
variable {α : Type} [Primcodable α] {c n i j k l e a b : α → ℕ}

theorem prim_slot (he : Primrec e) (hn : Primrec n) (hi : Primrec i) :
    Primrec fun p => slot (e p) (n p) (i p) :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_rec'
    (h := fun (_ : α) (p : ℕ × ℕ) => p.2.unpair.1)
    (Primrec.nat_sub.comp hn (Primrec.succ.comp hi)) he
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))).to₂))

theorem local_cell (tag : ℕ) (hi : Primrec i) (hj : Primrec j) :
    Local fun p u => cell u tag (i p) (j p) :=
  Local.bit (Primrec₂.natPair.comp (.const tag) (Primrec₂.natPair.comp hi hj))

theorem local_check (hc : Primrec c) (hn : Primrec n) (hi : Primrec i) (hj : Primrec j)
    (hk : Primrec k) (hl : Primrec l) (he : Primrec e) (ha : Primrec a) (hb : Primrec b) :
    Local fun p u => check (c p) (n p) (i p) (j p) (k p) (l p) (e p) (a p) (b p) u := by
  have si := prim_slot he hn hi
  have sj := prim_slot he hn hj
  have hu := local_cell 2 (FormulaCode.primrec_all.comp ha) he
  have hw := Primrec.succ.comp (Primrec₂.natPair.comp ha he)
  refine (local_cell 2 hc (.const 0)).neg.conj ?_
  refine (local_cell 0 hi hi).conj ?_
  refine ((local_cell 0 hi hj).imp (local_cell 0 hj hi)).conj ?_
  refine ((local_cell 0 hi hj).imp ((local_cell 0 hj hk).imp (local_cell 0 hi hk))).conj ?_
  refine ((local_cell 0 hi hk).imp ((local_cell 0 hj hl).imp
    ((local_cell 1 hi hj).iff (local_cell 1 hk hl)))).conj ?_
  refine (local_cell 2 (FormulaCode.primrec_bot.comp hn) he).neg.conj ?_
  refine ((Local.pure (Primrec.nat_lt.comp hi hn)).imp
    ((Local.pure (Primrec.nat_lt.comp hj hn)).imp
      (((local_cell 2 (prim_equal hn hi hj) he).iff (local_cell 0 si sj)).conj
        ((local_cell 2 (prim_edge hn hi hj) he).iff (local_cell 1 si sj))))).conj ?_
  refine ((Local.pure (Primrec.eq.comp (prim_arity.comp ha) (prim_arity.comp hb))).imp
    ((local_cell 2 (FormulaCode.primrec₂_imp.comp ha hb) he).iff
      ((local_cell 2 ha he).imp (local_cell 2 hb he)))).conj ?_
  exact (Local.pure (Primrec.eq.comp (prim_arity.comp ha) (.const 0))).neg.imp
    ((hu.imp (local_cell 2 ha (Primrec₂.natPair.comp he hi))).conj
      ((local_cell 2 ha (Primrec₂.natPair.comp he hw)).imp hu))

end

theorem local_condition : Local condition := by
  have s := (Primrec.snd : Primrec (@Prod.snd ℕ Index))
  have t := Primrec.snd.comp s
  have v := Primrec.snd.comp t
  have w := Primrec.snd.comp v
  have x := Primrec.snd.comp w
  have y := Primrec.snd.comp x
  have z := Primrec.snd.comp y
  exact local_check Primrec.fst (Primrec.fst.comp s) (Primrec.fst.comp t)
    (Primrec.fst.comp v) (Primrec.fst.comp w) (Primrec.fst.comp x) (Primrec.fst.comp y)
    (prim_generate.comp (Primrec.fst.comp z)) (prim_generate.comp (Primrec.snd.comp z))

/-- Pure first-order validity with equality and one binary relation is
recursively enumerable, using exactly the sentence codes of effective search. -/
theorem re_validity : REPred (consequences (∅ : lang.Theory)) := by
  apply (re_sentence.and local_condition.re_unsat).of_eq
  intro c
  constructor
  · rintro ⟨⟨φ, rfl⟩, hn⟩
    refine ⟨φ, rfl, (valid_iff_no_table φ).mpr ?_⟩
    rintro ⟨u, hu⟩
    exact hn ⟨u, (condition_iff _ _).mpr hu⟩
  · rintro ⟨φ, rfl, hv⟩
    refine ⟨⟨φ, rfl⟩, ?_⟩
    rintro ⟨u, hu⟩
    exact (valid_iff_no_table φ).mp hv ⟨u, (condition_iff _ _).mp hu⟩

theorem validity_recognizer : Nonempty (Recognizer (∅ : lang.Theory)) :=
  re_iff_recognizer.mp re_validity

/-- Every complete theory in this language with c.e. axioms decides
entailment on each computable family of sentences. -/
theorem decidable_family {T : lang.Theory} (h : T.IsComplete) (ha : REPred (axiomCodes T))
    {α : Type} [Primcodable α] (f : α → lang.Sentence)
    (hf : Computable fun a => (f a).code) : ComputablePred fun a => T ⊨ᵇ f a :=
  computable_of_validity h re_validity ha f hf

end VCSimpler.FO.GraphValidity
