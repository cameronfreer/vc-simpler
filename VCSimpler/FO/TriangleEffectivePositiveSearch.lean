module

public import VCSimpler.FO.TriangleEffectivePositiveCodes

/-! # Searching for a positive equivalent

The two components of a search index specify the matrix program and
the time allowed to recognize the universal comparison sentence. A failed
comparison therefore cannot prevent a later candidate from being tested.
-/

@[expose] public section

namespace VCSimpler.FO.EffectivePositive

open FirstOrder FirstOrder.Language GraphValidity HubFormulas EffectiveSearch Denumerable
open TriangleGraph (IsPositive)
open scoped EffectiveSearch.Graph

variable {T : lang.Theory}

/-- The semantic input to the search. -/
def Eliminates (T : lang.Theory) : Prop :=
  ∀ {n : ℕ} (φ : Form n), ∃ ψ : Form n, IsPositive ψ ∧ ψ.IsExistential ∧ (φ ⇔[T] ψ)

/-- The first input is the sentence code and the second is a search stage. -/
def Detects (T : lang.Theory) (d : ℕ → ℕ → Bool) : Prop :=
  ∀ c, (∃ t, d c t = true) ↔ consequences T c

/-- A correct translation has exactly the same parameter slots as the input.
Inputs outside the coding of graph formulas return zero. -/
structure Correct (T : lang.Theory) (f : ℕ → ℕ) : Prop where
  formula : ∀ {n} (φ : Form n), ∃ ψ : Form n,
    ψ.code = f φ.code ∧ IsPositive ψ ∧ ψ.IsExistential ∧ (φ ⇔[T] ψ)
  malformed : ∀ x, ¬Good x → f x = 0

def proposal (x k : ℕ) : ℕ :=
  candidate (arity x) (ofNat Program k.unpair.1)

theorem prim_proposal : Primrec₂ proposal :=
  prim_candidate.comp (prim_arity.comp .fst)
    ((Primrec.ofNat _).comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))

/-- Malformed input stops immediately. For genuine inputs success means
that the proposed formula passed the equivalence test. -/
def success (d : ℕ → ℕ → Bool) (x k : ℕ) : Bool :=
  !wellFormed x || d (comparison x (proposal x k)) k.unpair.2

variable {d : ℕ → ℕ → Bool}

theorem computable_success (hd : Computable₂ d) : Computable₂ (success d) :=
  Primrec.or.to_comp.comp (Primrec.not.comp (prim_wellFormed.comp Primrec.fst)).to_comp
    (hd.comp (prim_comparison.comp Primrec.fst prim_proposal).to_comp
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp)

theorem success_sound (hd : Detects T d) {n} (φ : Form n) {k : ℕ}
    (hs : success d φ.code k = true) :
    ∃ ψ : Form n, ψ.code = proposal φ.code k ∧
      IsPositive ψ ∧ ψ.IsExistential ∧ (φ ⇔[T] ψ) := by
  have hw := (wellFormed_iff _).mpr (show Good φ.code from ⟨n, φ, rfl⟩)
  simp only [success, hw, Bool.not_true, Bool.false_or] at hs
  obtain ⟨ψ, hp, he, hc⟩ := candidate_sound n (ofNat Program k.unpair.1)
  have hψ : ψ.code = proposal φ.code k := by rw [proposal, arity_code, hc]
  refine ⟨ψ, hψ, hp, he, (comparison_iff T φ ψ).mp ((hd _).mp ⟨k.unpair.2, ?_⟩)⟩
  rwa [hψ]

theorem terminates (elim : Eliminates T) (hd : Detects T d) (x : ℕ) :
    ∃ k, success d x k = true := by
  by_cases hx : Good x
  · obtain ⟨n, φ, rfl⟩ := hx
    obtain ⟨ψ, hp, he, eq⟩ := elim φ
    obtain ⟨p, hc⟩ := candidate_complete hp he
    obtain ⟨t, ht⟩ := (hd _).mpr ((comparison_iff T φ ψ).mpr eq)
    exact ⟨Nat.pair (Encodable.encode p) t, by simp [success, proposal, hc, ht]⟩
  · have hw : wellFormed x = false := Bool.eq_false_iff.mpr (fun h => hx ((wellFormed_iff x).mp h))
    exact ⟨0, by simp [success, hw]⟩

/-- Execute the search on arbitrary numbers. The semantic inputs are
proofs and no choice of a formula is needed by the program. -/
@[macro_inline]
def translate (elim : Eliminates T) (d : ℕ → ℕ → Bool) (hd : Detects T d) (x : ℕ) : ℕ :=
  bif wellFormed x then proposal x (Nat.find (terminates elim hd x)) else 0

theorem translate_correct (elim : Eliminates T) (hd : Detects T d) :
    Correct T (translate elim d hd) := by
  constructor
  · intro n φ
    have hw := (wellFormed_iff _).mpr (show Good φ.code from ⟨n, φ, rfl⟩)
    simpa only [translate, hw, Bool.cond_true] using
      success_sound hd φ (Nat.find_spec (terminates elim hd φ.code))
  · intro x hx
    have hw : wellFormed x = false := Bool.eq_false_iff.mpr (fun h => hx ((wellFormed_iff x).mp h))
    simp [translate, hw]

theorem computable_translate (elim : Eliminates T) (hd : Detects T d) (h : Computable₂ d) :
    Computable (translate elim d hd) := by
  have hc : ComputablePred fun p : ℕ × ℕ => success d p.1 p.2 = true :=
    Computable.computablePred ((computable_success h).of_eq fun _ => by simp)
  have hf := Computable.find (P := fun x k => success d x k = true) hc (terminates elim hd)
  exact prim_wellFormed.to_comp.cond (prim_proposal.to_comp.comp Computable.id hf)
    (Computable.const 0)

/-- Direct connection to the program representing a recursively enumerable
consequence set. -/
theorem detects_hit (e : Recognizer T) : Detects T (hit e.program) := by
  intro c
  rw [e.correct, Part.dom_iff_mem]
  simp only [hit, Option.isSome_iff_exists, Nat.Partrec.Code.evaln_complete, Option.mem_def]
  exact exists_comm

theorem prim_hit (e : Recognizer T) : Primrec₂ (hit e.program) :=
  Nat.Partrec.Code.primrec₂_evaln_isSome.comp ((Primrec.const e.program).pair Primrec.snd)
    Primrec.fst

/-- A decider can be used as a one-step recognizer. -/
theorem detects_decider {b : ℕ → Bool} (hb : ∀ c, b c = true ↔ consequences T c) :
    Detects T (fun c _ => b c) := by
  intro c
  simp [hb]

/-- A stream listing consequences supplies the same search interface. -/
theorem detects_enumerator (e : Enumerator T) :
    Detects T (fun c k => e.output k == c) := by
  intro c
  simpa using e.correct c

/-- Existence of a total computable code translator from
enumerability of consequences and semantic elimination. -/
theorem exists_translation (elim : Eliminates T) (hr : REPred (consequences T)) :
    ∃ f : ℕ → ℕ, Computable f ∧ Correct T f := by
  obtain ⟨e⟩ := re_iff_recognizer.mp hr
  exact ⟨_, computable_translate elim (detects_hit e) (prim_hit e).to_comp,
    translate_correct elim (detects_hit e)⟩

end VCSimpler.FO.EffectivePositive
