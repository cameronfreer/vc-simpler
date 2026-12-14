module

public import VCSimpler.FO.TriangleValidityTable

/-! # Naming counterexamples at fixed addresses

The numbering of elements need not be onto. It contains witnesses for
failed universal formulas on the named tuples. All choices below occur
in the semantic proof of existence of a table.
-/

@[expose] public section

namespace VCSimpler.FO.GraphValidity

open FirstOrder FirstOrder.Language HubFormulas
open scoped EffectiveSearch.Graph

variable {M : Type} [lang.Structure M] [Nonempty M] {n : ℕ}

private def fails (c : ℕ) (xs : ∀ n, Fin n → M) (x : M) : Prop :=
  ∃ n, ∃ φ : Form (n+1), φ.code = c ∧ ¬φ.Realize default (Fin.snoc (xs n) x)

private noncomputable def pick (c : ℕ) (xs : ∀ n, Fin n → M) : M :=
  Classical.epsilon (fails c xs)

private theorem pick_spec (xs : ∀ n, Fin n → M) (φ : Form (n+1))
    (h : φ.Realize default (Fin.snoc (xs n) (pick φ.code xs))) :
    φ.all.Realize default (xs n) := by
  rw [BoundedFormula.realize_all]
  intro x
  by_contra hx
  have bad : ∃ y, fails φ.code xs y := ⟨x, n, φ, rfl, hx⟩
  obtain ⟨m, ψ, hc, hn⟩ := Classical.epsilon_spec bad
  have he := congrArg (fun k : ℕ => k.unpair.1) hc
  simp only [BoundedFormula.unpair_code_fst, Nat.succ.injEq] at he
  subst m
  cases BoundedFormula.code_injective hc
  exact hn h

variable (M) in
private noncomputable def name : ℕ → M
  | 0 => Classical.arbitrary M
  | k + 1 => pick k.unpair.1 fun n i => name (slot k.unpair.2 n i)
termination_by k => k
decreasing_by
  exact Nat.lt_succ_of_le ((slot_le _ _ _).trans (Nat.unpair_right_le k))

private theorem name_spec (φ : Form (n+1)) (e : ℕ)
    (h : φ.Realize default (env (name M) (Nat.pair e (witness φ.code e)) (n+1))) :
    φ.all.Realize default (env (name M) e n) := by
  rw [env_pair, witness, name.eq_2, Nat.unpair_pair] at h
  exact pick_spec (env (name M) e) φ h

private def meaning (g : ℕ → M) (tag x y : ℕ) : Prop :=
  match tag with
  | 0 => g x = g y
  | 1 => Structure.RelMap adj ![g x, g y]
  | _ => ∃ n, ∃ φ : Form n, φ.code = x ∧ φ.Realize default (env g y n)

open Classical in
private noncomputable def table (g : ℕ → M) : Table := fun k =>
  decide (meaning g k.unpair.1 k.unpair.2.unpair.1 k.unpair.2.unpair.2)

omit [Nonempty M] in
private theorem cell_table (g : ℕ → M) (tag x y : ℕ) :
    cell (table g) tag x y ↔ meaning g tag x y := by
  simp [cell, table]

omit [Nonempty M] in
private theorem sat_table (g : ℕ → M) (φ : Form n) (e : ℕ) :
    sat (table g) φ.code e ↔ φ.Realize default (env g e n) := by
  rw [sat, cell_table]
  refine ⟨?_, fun h => ⟨n, φ, rfl, h⟩⟩
  rintro ⟨m, ψ, he, hh⟩
  have eq := congrArg (fun k : ℕ => k.unpair.1) he
  simp only [BoundedFormula.unpair_code_fst] at eq
  subst m
  cases BoundedFormula.code_injective he
  exact hh

variable (M) in
private theorem rules_table : Rules (table (name M)) := by
  have eq (i j) : same (table (name M)) i j ↔ name M i = name M j :=
    cell_table _ _ _ _
  have rel (i j) : link (table (name M)) i j ↔ Structure.RelMap adj ![name M i, name M j] :=
    cell_table _ _ _ _
  constructor
  · intro i
    exact (eq _ _).mpr rfl
  · intro i j h
    exact (eq _ _).mpr ((eq _ _).mp h).symm
  · intro i j k h g
    exact (eq _ _).mpr (((eq _ _).mp h).trans ((eq _ _).mp g))
  · intro i j k l h g
    rw [rel, rel, (eq _ _).mp h, (eq _ _).mp g]
  · intro n e
    rw [sat_table]
    exact BoundedFormula.realize_bot.not.mpr id
  · intro n i j e
    rw [sat_table, eq]
    rfl
  · intro n i j e
    rw [sat_table, rel]
    unfold edge
    rw [BoundedFormula.Realize]
    apply iff_of_eq
    congr 1
    funext k
    fin_cases k <;> rfl
  · intro n φ ψ e
    rw [sat_table, sat_table, sat_table]
    rfl
  · intro n φ e x
    rw [sat_table, sat_table, env_pair, BoundedFormula.realize_all]
    exact fun h => h _
  · intro n φ e
    rw [sat_table, sat_table]
    exact name_spec φ e

/-- Validity for arbitrary binary structures is exactly absence of a table
satisfying the local rules and denying the sentence. -/
theorem valid_iff_no_table (φ : lang.Sentence) :
    (∅ : lang.Theory) ⊨ᵇ φ ↔ ¬ ∃ u, Rules u ∧ ¬sat u φ.code 0 := by
  constructor
  · rintro h ⟨u, r, hn⟩
    exact hn (r.of_valid φ h)
  · intro h
    apply Theory.models_sentence_iff.mpr
    intro M
    have hh := (sat_table (name M) φ 0).mp
      (of_not_not fun hn => h ⟨_, rules_table M, hn⟩)
    unfold Sentence.Realize Formula.Realize
    convert hh using 1

end VCSimpler.FO.GraphValidity
