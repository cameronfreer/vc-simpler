module

public import VCSimpler.FO.TriangleEffectivePositive
public import VCSimpler.FO.TriangleEffectivePositiveUnbind
import TauCeti.ModelTheory.Complexity

/-! # Positive elimination with ordinary free variables

The first input to the translator is the number of free variables. The
formula code specifies the additional in-scope bound variables. Both counts
are preserved, including inside an existential prefix.
-/

@[expose] public section

namespace VCSimpler.FO.EffectivePositive

open FirstOrder FirstOrder.Language HubFormulas GraphValidity
open TriangleGraph (IsPositive)
open scoped EffectiveSearch.Graph

namespace Free

variable {m n k : ℕ}

abbrev OpenForm (n k : ℕ) := lang.BoundedFormula (Fin n) k

def pack (φ : OpenForm n k) : Form (n+k) :=
  φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)

private theorem split_term (t : lang.Term (Empty ⊕ Fin (n+k))) :
    ∃ s : lang.Term (Fin n ⊕ Fin k),
      s.relabel (BoundedFormula.relabelAux (Sum.inr : Fin n → Empty ⊕ Fin n) k) = t := by
  obtain ⟨i, rfl⟩ := term_var t
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact ⟨.var (.inl j), rfl⟩
  · exact ⟨.var (.inr j), rfl⟩

private theorem split_atom {φ : Form (n+k)} (h : φ.IsAtomic) :
    ∃ ψ : OpenForm n k, ψ.IsAtomic ∧ pack ψ = φ := by
  cases h with
  | equal s t =>
    obtain ⟨a, rfl⟩ := split_term s
    obtain ⟨b, rfl⟩ := split_term t
    exact ⟨_, .equal a b, rfl⟩
  | rel r ts =>
    choose ss hss using fun i => split_term (ts i)
    refine ⟨_, .rel r ss, ?_⟩
    change BoundedFormula.rel r (fun i => (ss i).relabel
      (BoundedFormula.relabelAux (Sum.inr : Fin n → Empty ⊕ Fin n) k)) =
      BoundedFormula.rel r ts
    rw [funext hss]

private theorem split_matrix {φ : Form m} (hp : IsPositive φ) (hq : φ.IsQF) (h : n+k = m) :
    ∃ ψ : OpenForm n k, IsPositive ψ ∧ ψ.IsQF ∧ (pack ψ).code = φ.code := by
  induction hp with
  | @atomic m φ ha =>
    subst m
    obtain ⟨ψ, hψ, hpack⟩ := split_atom ha
    exact ⟨ψ, .atomic hψ, hψ.isQF, congrArg BoundedFormula.code hpack⟩
  | @inf m φ θ _ _ ih ik =>
    obtain ⟨ha, hb⟩ := BoundedFormula.isQF_inf_iff.mp hq
    obtain ⟨a, pa, qa, ea⟩ := ih ha h
    obtain ⟨b, pb, qb, eb⟩ := ik hb h
    refine ⟨a ⊓ b, pa.inf pb, qa.inf qb, ?_⟩
    change (pack a ⊓ pack b).code = _
    rw [BoundedFormula.code_inf, ea, eb, BoundedFormula.code_inf]
  | @sup m φ θ _ _ ih ik =>
    obtain ⟨ha, hb⟩ := BoundedFormula.isQF_sup_iff.mp hq
    obtain ⟨a, pa, qa, ea⟩ := ih ha h
    obtain ⟨b, pb, qb, eb⟩ := ik hb h
    refine ⟨a ⊔ b, pa.sup pb, qa.sup qb, ?_⟩
    change (pack a ⊔ pack b).code = _
    rw [BoundedFormula.code_sup, ea, eb, BoundedFormula.code_sup]
  | ex _ _ => exact (BoundedFormula.not_ex_isQF _ hq).elim

private theorem split_prefix {φ : Form m} (hp : IsPositive φ) (he : φ.IsExistential)
    (h : n+k = m) :
    ∃ ψ : OpenForm n k, IsPositive ψ ∧ ψ.IsExistential ∧ (pack ψ).code = φ.code := by
  induction he generalizing k with
  | of_isQF hq =>
    obtain ⟨ψ, p, q, e⟩ := split_matrix hp hq h
    exact ⟨ψ, p, q.isExistential, e⟩
  | ex _ ih =>
    obtain ⟨ψ, p, q, e⟩ := ih (k := k+1) hp.of_ex (by omega)
    refine ⟨ψ.ex, p.ex, q.ex, ?_⟩
    have eq : pack ψ.ex = (pack ψ).ex := BoundedFormula.relabel_ex _ _
    rw [eq, BoundedFormula.code_ex, e, BoundedFormula.code_ex]

/-- Splitting off the free variables preserves the strict prenex fragment. -/
theorem split_positive {φ : Form (n+k)} (hp : IsPositive φ) (he : φ.IsExistential) :
    ∃ ψ : OpenForm n k, IsPositive ψ ∧ ψ.IsExistential ∧ pack ψ = φ := by
  obtain ⟨ψ, p, e, hc⟩ := split_prefix (n := n) (k := k) hp he rfl
  exact ⟨ψ, p, e, BoundedFormula.code_injective hc⟩

variable {T : lang.Theory}

theorem iff_of_pack {φ ψ : OpenForm n k} (h : pack φ ⇔[T] pack ψ) : φ ⇔[T] ψ := by
  intro M v xs
  have he := h.realize_bd_iff (v := (default : Empty → M)) (xs := Fin.append v xs)
  have hv : Sum.elim (default : Empty → M) (Fin.append v xs ∘ Fin.castAdd k) ∘
      (Sum.inr : Fin n → Empty ⊕ Fin n) = v := by
    funext j
    exact Fin.append_left v xs j
  have hx : Fin.append v xs ∘ Fin.natAdd n = xs := funext (Fin.append_right v xs)
  rw [pack, pack, BoundedFormula.realize_relabel, BoundedFormula.realize_relabel, hv, hx] at he
  exact BoundedFormula.realize_iff.mpr he

open Auxiliary.EffectiveAge.Binding (bindCode primrec_bindCode code_bind)

/-- This uses Mathlib's original free-variable formula code on both sides. -/
def onCodes (f : ℕ → ℕ) (n x : ℕ) : ℕ :=
  Unbind.code n (f (bindCode n x))

theorem computable_onCodes {f : ℕ → ℕ} (hf : Computable f) : Computable₂ (onCodes f) :=
  Unbind.prim_code.to_comp.comp Computable.fst (hf.comp primrec_bindCode.to_comp)

theorem onCodes_correct {f : ℕ → ℕ} (h : Correct T f) (φ : OpenForm n k) :
    ∃ ψ : OpenForm n k, ψ.code = onCodes f n φ.code ∧
      IsPositive ψ ∧ ψ.IsExistential ∧ (φ ⇔[T] ψ) := by
  obtain ⟨θ, hc, hp, he, eq⟩ := h.formula (pack φ)
  obtain ⟨ψ, p, e, rfl⟩ := split_positive hp he
  refine ⟨ψ, ?_, p, e, iff_of_pack eq⟩
  unfold pack at hc
  rw [onCodes, ← code_bind, ← hc, Unbind.code_relabel]

/-- Decode an output at the original variable counts. This is used only
after the code has been certified by `onCodes_correct`. -/
def readOutput (n k x : ℕ) : Option (OpenForm n k) :=
  match Encodable.decode
      (α := ℕ × List ((Σ j, lang.Term (Fin n ⊕ Fin j)) ⊕ ((Σ l, lang.Relations l) ⊕ ℕ))) x with
  | some (_, l) =>
    match BoundedFormula.listDecode l with
    | [⟨j, φ⟩] => if h : j = k then some (h ▸ φ) else none
    | _ => none
  | none => none

@[simp] theorem readOutput_code (φ : OpenForm n k) : readOutput n k φ.code = some φ := by
  have hd : BoundedFormula.listDecode φ.listEncode = [⟨k, φ⟩] := by
    simpa using BoundedFormula.listDecode_encode_list (L := lang) (α := Fin n) [⟨k, φ⟩]
  simp only [readOutput, BoundedFormula.code_def, Encodable.encodek, hd, ↓reduceDIte]

variable {f : ℕ → ℕ}

theorem readOutput_some (h : Correct T f) (φ : OpenForm n k) :
    (readOutput n k (onCodes f n φ.code)).isSome = true := by
  obtain ⟨ψ, he, _⟩ := onCodes_correct h φ
  rw [← he, readOutput_code]
  rfl

/-- Recover the positive equivalent in precisely the same Mathlib type. -/
@[macro_inline]
def typed (h : Correct T f) (φ : OpenForm n k) : OpenForm n k :=
  (readOutput n k (onCodes f n φ.code)).get (readOutput_some h φ)

theorem typed_spec (h : Correct T f) (φ : OpenForm n k) :
    (typed h φ).code = onCodes f n φ.code ∧ IsPositive (typed h φ) ∧
      (typed h φ).IsExistential ∧ (φ ⇔[T] typed h φ) := by
  obtain ⟨ψ, he, hs⟩ := onCodes_correct h φ
  have hget : some (typed h φ) = readOutput n k (onCodes f n φ.code) :=
    Option.some_get (readOutput_some h φ)
  rw [← he, readOutput_code] at hget
  rw [Option.some.inj hget]
  exact ⟨he, hs⟩

/-- Execute elimination on ordinary free-variable formulas from a
semidecision program for the graph theory's consequences. -/
def eliminate (e : EffectiveSearch.Recognizer Auxiliary.graphTheory)
    (φ : OpenForm n k) : OpenForm n k :=
  typed (fromRecognizer_correct e) φ

theorem eliminate_spec (e : EffectiveSearch.Recognizer Auxiliary.graphTheory) (φ : OpenForm n k) :
    (eliminate e φ).code = onCodes (fromRecognizer e) n φ.code ∧
      IsPositive (eliminate e φ) ∧ (eliminate e φ).IsExistential ∧
      (φ ⇔[Auxiliary.graphTheory] eliminate e φ) :=
  typed_spec (fromRecognizer_correct e) φ

theorem computable_eliminate (e : EffectiveSearch.Recognizer Auxiliary.graphTheory) :
    Computable₂ (onCodes (fromRecognizer e)) :=
  computable_onCodes (computable_fromRecognizer e)

end Free
end VCSimpler.FO.EffectivePositive

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language HubFormulas EffectivePositive EffectiveSearch
open scoped EffectiveSearch.Graph

/-- Corollary 3.4 on Mathlib codes with ordinary free variables. One total
recursive function works uniformly in both the number of free variables
and the number of bound variables already in scope. -/
theorem graphTheory_effective_positive_free (h : REPred (consequences graphTheory)) :
    ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧
      ∀ n k (φ : HubFormulas.lang.BoundedFormula (Fin n) k),
        ∃ ψ : HubFormulas.lang.BoundedFormula (Fin n) k, ψ.code = g n φ.code ∧
          TriangleGraph.IsPositive ψ ∧ ψ.IsExistential ∧ (φ ⇔[graphTheory] ψ) := by
  obtain ⟨f, hf, hc⟩ := graphTheory_effective_positive h
  exact ⟨Free.onCodes f, Free.computable_onCodes hf, fun _ _ => Free.onCodes_correct hc⟩

end VCSimpler.FO.Auxiliary
