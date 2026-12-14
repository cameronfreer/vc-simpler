module

public import VCSimpler.FO.TriangleEffectivePositiveSyntax
public import VCSimpler.FO.TriangleValidityCodes

/-! # Open graph formula codes and equivalence tests

The initial segment of variables is represented by the ambient arity of a
bounded formula over `Empty`. Universal closure turns a comparison into a
sentence. It also reduces well-formedness to the existing test for sentences.
-/

@[expose] public section

namespace VCSimpler.FO.EffectivePositive

open FirstOrder FirstOrder.Language GraphValidity HubFormulas TauCeti EffectiveSearch
open scoped EffectiveSearch.Graph

variable {n : ℕ}

/-- Universally close all the parameter slots. -/
def closeCode (x : ℕ) : ℕ := FormulaCode.all^[arity x] x

theorem prim_closeCode : Primrec closeCode :=
  Primrec.nat_iterate (h := fun _ => FormulaCode.all) prim_arity Primrec.id
    (FormulaCode.primrec_all.comp .snd).to₂

theorem code_alls (φ : Form n) : φ.alls.code = closeCode φ.code := by
  induction n with
  | zero => simp [BoundedFormula.alls, closeCode]
  | succ n ih =>
    rw [BoundedFormula.alls, ih]
    rw [closeCode, closeCode, arity_code, arity_code, BoundedFormula.code_all,
      Function.iterate_succ_apply]

private def letters (x : ℕ) := Denumerable.ofNat (List ℕ) x.unpair.2

private theorem peel {x : ℕ} (hx : arity x = n + 1) (φ : Form n)
    (h : φ.code = FormulaCode.all x) : ∃ ψ : Form (n+1), ψ.code = x := by
  have hl := congrArg letters h
  cases φ with
  | falsum =>
    change letters (⊥ : Form n).code = _ at hl
    simp [BoundedFormula.code_bot, FormulaCode.bot_def, FormulaCode.all_def, letters] at hl
  | equal s t =>
    obtain ⟨i, rfl⟩ := term_var s
    obtain ⟨j, rfl⟩ := term_var t
    simp [code_equal, equalCode, variableCode, FormulaCode.all_def, letters] at hl
    omega
  | rel R ts =>
    change HubFormulas.Rel _ at R
    cases R
    obtain ⟨i, j, rfl⟩ := tuple_var ts
    change letters (GraphValidity.edge i j).code = _ at hl
    simp [code_edge, edgeCode, FormulaCode.all_def, letters] at hl
  | imp φ ψ =>
    simp [BoundedFormula.code_imp, FormulaCode.imp_def, FormulaCode.all_def, letters] at hl
  | all ψ =>
    refine ⟨ψ, ?_⟩
    simp only [BoundedFormula.code_all, letters, FormulaCode.all_def, Nat.unpair_pair,
      Denumerable.ofNat_encode, List.cons.injEq, true_and] at hl
    have he := congrArg Encodable.encode hl
    simp only [Denumerable.encode_ofNat] at he
    have hd : ψ.code.unpair = x.unpair := Prod.ext ((arity_code ψ).trans hx.symm) he
    simpa only [Nat.pair_unpair] using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) hd

/-- Universal closure cannot turn an ill-formed open code into a sentence. -/
theorem good_iff_closed (x : ℕ) :
    Good x ↔ ∃ σ : lang.Sentence, σ.code = closeCode x := by
  constructor
  · rintro ⟨n, φ, rfl⟩
    exact ⟨φ.alls, code_alls φ⟩
  · suffices ∀ n y, arity y = n → (∃ σ : lang.Sentence, σ.code = FormulaCode.all^[n] y) →
        ∃ φ : Form n, φ.code = y from fun h => ⟨arity x, this _ x rfl h⟩
    intro n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      intro y hy h
      rw [Function.iterate_succ_apply] at h
      have ha : arity (FormulaCode.all y) = n := by
        change y.unpair.1 = n + 1 at hy
        simp [arity, FormulaCode.unpair_all_fst, hy]
      obtain ⟨φ, hφ⟩ := ih _ ha h
      exact peel hy φ hφ

theorem prim_good : PrimrecPred Good :=
  (prim_sentence.comp prim_closeCode).of_eq fun x => (good_iff_closed x).symm

/-- Check the decoded arity and re-encode to exclude junk accepted by the
underlying list decoder. -/
def parse (n x : ℕ) : Option (Form n) :=
  match Encodable.decode
      (α := ℕ × List ((Σ k, lang.Term (Empty ⊕ Fin k)) ⊕ ((Σ l, lang.Relations l) ⊕ ℕ))) x with
  | some (_, l) =>
    match BoundedFormula.listDecode l with
    | [⟨m, φ⟩] => if h : m = n then
        if φ.code = x then some (h ▸ φ) else none
      else none
    | _ => none
  | none => none

@[simp] theorem parse_code (φ : Form n) : parse n φ.code = some φ := by
  have hd : BoundedFormula.listDecode φ.listEncode = [⟨n, φ⟩] := by
    simpa using BoundedFormula.listDecode_encode_list (L := lang) (α := Empty) [⟨n, φ⟩]
  simp only [parse, BoundedFormula.code_def, Encodable.encodek, hd, ↓reduceDIte, ↓reduceIte]

theorem parse_sound {x : ℕ} {φ : Form n} (h : parse n x = some φ) : φ.code = x := by
  unfold parse at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  subst_vars
  split at h <;> simp_all

def wellFormed (x : ℕ) := (parse (arity x) x).isSome

theorem wellFormed_iff (x : ℕ) : wellFormed x = true ↔ Good x := by
  rw [wellFormed, Option.isSome_iff_exists]
  constructor
  · rintro ⟨φ, h⟩
    exact ⟨_, φ, parse_sound h⟩
  · rintro ⟨m, φ, rfl⟩
    rw [arity_code]
    exact ⟨φ, parse_code φ⟩

theorem prim_wellFormed : Primrec wellFormed := by
  have hw : PrimrecPred fun x => wellFormed x = true :=
    prim_good.of_eq fun x => (wellFormed_iff x).symm
  exact hw.decide.of_eq fun x => by simp

/-- Code of the universal closure of the biconditional. -/
def comparison (x y : ℕ) : ℕ := closeCode (FormulaCode.iff x y)

theorem prim_comparison : Primrec₂ comparison :=
  prim_closeCode.comp₂ FormulaCode.primrec₂_iff

theorem code_comparison (φ ψ : Form n) :
    (φ.iff ψ).alls.code = comparison φ.code ψ.code := by
  rw [code_alls, BoundedFormula.code_iff, comparison]

theorem comparison_iff (T : lang.Theory) (φ ψ : Form n) :
    consequences T (comparison φ.code ψ.code) ↔ (φ ⇔[T] ψ) := by
  rw [← code_comparison, consequences_code, Theory.models_sentence_iff, Theory.Iff]
  constructor
  · intro h M v xs
    rw [Subsingleton.elim v default]
    exact BoundedFormula.realize_alls.mp (h M) xs
  · intro h M
    exact BoundedFormula.realize_alls.mpr (h M default)

end VCSimpler.FO.EffectivePositive
