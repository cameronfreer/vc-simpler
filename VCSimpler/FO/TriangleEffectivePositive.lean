module

public import VCSimpler.FO.TriangleEffectivePositiveSearch
public import VCSimpler.FO.AuxiliaryPositive

/-! # Corollary 3.4. Effective existential positive elimination in the graph theory

The translator uses a program for semantic consequences. It works uniformly
in the number of parameter slots. An explicit consequence decider or a stream
of all consequences can be used in place of the semidecision program.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language EffectiveSearch GraphValidity HubFormulas
open TriangleGraph (IsPositive)
open scoped EffectiveSearch.Graph

namespace EffectivePositive

variable {T : lang.Theory} {f : ℕ → ℕ} {n : ℕ}

namespace Correct

theorem parses (h : Correct T f) (φ : Form n) :
    (parse n (f φ.code)).isSome = true := by
  obtain ⟨ψ, he, _⟩ := h.formula φ
  rw [← he, parse_code]
  rfl

/-- Recover the actual formula from the computed output, preserving its arity. -/
@[macro_inline]
def typed (h : Correct T f) (φ : Form n) : Form n :=
  (parse n (f φ.code)).get (h.parses φ)

theorem typed_code (h : Correct T f) (φ : Form n) : (h.typed φ).code = f φ.code :=
  parse_sound (Option.some_get (h.parses φ)).symm

theorem typed_spec (h : Correct T f) (φ : Form n) :
    IsPositive (h.typed φ) ∧ (h.typed φ).IsExistential ∧ (φ ⇔[T] h.typed φ) := by
  obtain ⟨ψ, he, hs⟩ := h.formula φ
  rwa [BoundedFormula.code_injective ((h.typed_code φ).trans he.symm)]

theorem realize_iff (h : Correct T f) (φ : Form n) {M : Type*}
    [lang.Structure M] [Nonempty M] [M ⊨ T] (v : Fin n → M) :
    φ.Realize default v ↔ (h.typed φ).Realize default v :=
  (h.typed_spec φ).2.2.realize_bd_iff

end Correct

/-- The semantic existence proof supplies termination independently of
any computability hypothesis. -/
theorem graph_eliminates : Eliminates Auxiliary.graphTheory :=
  fun φ => Auxiliary.graphTheory_positive_bounded φ

theorem graph_program (φ : Form n) :
    ∃ p : Program, consequences Auxiliary.graphTheory
      (comparison φ.code (candidate n p)) := by
  obtain ⟨ψ, hp, he, h⟩ := Auxiliary.graphTheory_positive_bounded φ
  obtain ⟨p, hc⟩ := candidate_complete hp he
  exact ⟨p, by rw [hc]; exact (comparison_iff _ _ _).mpr h⟩

/-- Total code translation using only a recognizer of consequences of T. -/
def fromRecognizer (e : Recognizer Auxiliary.graphTheory) : ℕ → ℕ :=
  translate graph_eliminates (hit e.program) (detects_hit e)

theorem fromRecognizer_correct (e : Recognizer Auxiliary.graphTheory) :
    Correct Auxiliary.graphTheory (fromRecognizer e) :=
  translate_correct graph_eliminates (detects_hit e)

theorem computable_fromRecognizer (e : Recognizer Auxiliary.graphTheory) :
    Computable (fromRecognizer e) :=
  computable_translate graph_eliminates (detects_hit e) (prim_hit e).to_comp

/-- Formula-valued version of the same algorithm. -/
def eliminate (e : Recognizer Auxiliary.graphTheory) (φ : Form n) : Form n :=
  (fromRecognizer_correct e).typed φ

theorem code_eliminate (e : Recognizer Auxiliary.graphTheory) (φ : Form n) :
    (eliminate e φ).code = fromRecognizer e φ.code :=
  (fromRecognizer_correct e).typed_code φ

theorem eliminate_spec (e : Recognizer Auxiliary.graphTheory) (φ : Form n) :
    IsPositive (eliminate e φ) ∧ (eliminate e φ).IsExistential ∧
      (φ ⇔[Auxiliary.graphTheory] eliminate e φ) :=
  (fromRecognizer_correct e).typed_spec φ

/-- Variant taking a Boolean decision procedure for consequence. -/
def fromDecider (b : ℕ → Bool) (hb : ∀ c, b c = true ↔ consequences Auxiliary.graphTheory c) :
    ℕ → ℕ :=
  translate graph_eliminates (fun c _ => b c) (detects_decider hb)

theorem fromDecider_correct {b : ℕ → Bool}
    (hb : ∀ c, b c = true ↔ consequences Auxiliary.graphTheory c) :
    Correct Auxiliary.graphTheory (fromDecider b hb) :=
  translate_correct graph_eliminates (detects_decider hb)

theorem computable_fromDecider {b : ℕ → Bool}
    (hb : ∀ c, b c = true ↔ consequences Auxiliary.graphTheory c) (hc : Computable b) :
    Computable (fromDecider b hb) :=
  computable_translate graph_eliminates (detects_decider hb) (hc.comp Computable.fst)

/-- Variant taking a computable stream of consequence codes. -/
def fromEnumerator (e : Enumerator Auxiliary.graphTheory) : ℕ → ℕ :=
  translate graph_eliminates _ (detects_enumerator e)

theorem fromEnumerator_correct (e : Enumerator Auxiliary.graphTheory) :
    Correct Auxiliary.graphTheory (fromEnumerator e) :=
  translate_correct graph_eliminates (detects_enumerator e)

theorem computable_fromEnumerator (e : Enumerator Auxiliary.graphTheory) :
    Computable (fromEnumerator e) :=
  computable_translate graph_eliminates (detects_enumerator e)
    (Primrec.beq.to_comp.comp (e.computable.comp Computable.snd) Computable.fst)

end EffectivePositive

namespace Auxiliary

/-- For Corollary 3.4, recursive enumerability already suffices. The same
recursive function translates every finite arity and rejects malformed input. -/
theorem graphTheory_effective_positive (h : REPred (consequences graphTheory)) :
    ∃ f : ℕ → ℕ, Computable f ∧ EffectivePositive.Correct graphTheory f :=
  EffectivePositive.exists_translation EffectivePositive.graph_eliminates h

theorem graphTheory_effective_positive_of_computable
    (h : ComputablePred (consequences graphTheory)) :
    ∃ f : ℕ → ℕ, Computable f ∧ EffectivePositive.Correct graphTheory f :=
  graphTheory_effective_positive h.to_re

end Auxiliary
end VCSimpler.FO
