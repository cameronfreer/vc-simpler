module

public import Mathlib.ModelTheory.Satisfiability
public import TauCeti.ModelTheory.Encoding.BoundedFormula
public import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Enumeration.Range
import TauCeti.Computability.RE

/-! # Deciding a complete theory from a program recognizing its consequences

Run the same program on the codes of a sentence and its negation with increasing
time bounds. Completeness supplies termination and satisfiability makes the
answer unambiguous. The program is an explicit input to the algorithm.
-/

@[expose] public section

namespace VCSimpler.FO.EffectiveSearch

open FirstOrder FirstOrder.Language
open Nat.Partrec (Code)

variable {L : Language} [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)]
  {T : L.Theory}

/-- The codes of consequences, excluding malformed codes. -/
def consequences (T : L.Theory) (x : ℕ) : Prop :=
  ∃ φ : L.Sentence, φ.code = x ∧ T ⊨ᵇ φ

@[simp]
theorem consequences_code (φ : L.Sentence) : consequences T φ.code ↔ T ⊨ᵇ φ := by
  simp [consequences]

/-- A semidecision program for semantic consequence. -/
structure Recognizer (T : L.Theory) where
  program : Code
  correct : ∀ x, consequences T x ↔ (program.eval x).Dom

theorem re_iff_recognizer : REPred (consequences T) ↔ Nonempty (Recognizer T) := by
  rw [TauCeti.Enumeration.rePred_iff_exists_code]
  exact ⟨fun ⟨p, hp⟩ => ⟨⟨p, hp⟩⟩, fun ⟨e⟩ => ⟨e.program, e.correct⟩⟩

/-- Bounded proof search using the supplied program. -/
def hit (p : Code) (x s : ℕ) : Bool := (Code.evaln s p x).isSome

theorem hit_iff (e : Recognizer T) (φ : L.Sentence) :
    (∃ s, hit e.program φ.code s = true) ↔ T ⊨ᵇ φ := by
  rw [← consequences_code, e.correct, Part.dom_iff_mem]
  simp only [hit, Option.isSome_iff_exists, Code.evaln_complete, Option.mem_def]
  exact exists_comm

theorem terminates (e : Recognizer T) (h : T.IsComplete) (φ : L.Sentence) :
    ∃ s, hit e.program φ.code s = true ∨ hit e.program φ.not.code s = true := by
  rcases h.2 φ with hp | hn
  · obtain ⟨s, hs⟩ := (hit_iff e φ).2 hp
    exact ⟨s, .inl hs⟩
  · obtain ⟨s, hs⟩ := (hit_iff e φ.not).2 hn
    exact ⟨s, .inr hs⟩

/-- Search both signs up to the first successful stage. -/
def search (e : Recognizer T) (h : T.IsComplete) (φ : L.Sentence) : Bool :=
  hit e.program φ.code (Nat.find (terminates e h φ))

theorem search_iff (e : Recognizer T) (h : T.IsComplete) (φ : L.Sentence) :
    search e h φ = true ↔ T ⊨ᵇ φ := by
  refine ⟨fun hs => (hit_iff e φ).1 ⟨_, hs⟩, fun hp => ?_⟩
  refine (Nat.find_spec (terminates e h φ)).resolve_right fun hn => ?_
  exact (h.models_not_iff φ).1 ((hit_iff e φ.not).1 ⟨_, hn⟩) hp

/-- A decision procedure for entailment on sentences. -/
@[instance_reducible]
def decider (e : Recognizer T) (h : T.IsComplete) :
    DecidablePred (fun φ : L.Sentence => T ⊨ᵇ φ) :=
  fun φ => decidable_of_iff _ (search_iff e h φ)

/-- Parse a single closed formula and check its code, since the list decoder
may also return default formulas on invalid input. -/
def readSentence (L : Language) [Encodable (Σ i, L.Functions i)]
    [Encodable (Σ i, L.Relations i)] (x : ℕ) : Option L.Sentence :=
  match Encodable.decode
      (α := ℕ × List ((Σ k, L.Term (Empty ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ ℕ))) x with
  | some (_, letters) =>
    match BoundedFormula.listDecode letters with
    | [⟨0, φ⟩] => if φ.code = x then some φ else none
    | _ => none
  | none => none

@[simp]
theorem readSentence_code (φ : L.Sentence) : readSentence L φ.code = some φ := by
  have hd : BoundedFormula.listDecode φ.listEncode = [⟨0, φ⟩] := by
    simpa using BoundedFormula.listDecode_encode_list (L := L) (α := Empty) [⟨0, φ⟩]
  simp only [readSentence, BoundedFormula.code_def, Encodable.encodek, hd, ↓reduceIte]

theorem readSentence_sound {x : ℕ} {φ : L.Sentence} (h : readSentence L x = some φ) :
    φ.code = x := by
  unfold readSentence at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> simp_all

/-- Total search on natural numbers, answering false on malformed input. -/
def decideCode (e : Recognizer T) (h : T.IsComplete) (x : ℕ) : Bool :=
  match readSentence L x with
  | some φ => search e h φ
  | none => false

theorem decideCode_iff (e : Recognizer T) (h : T.IsComplete) (x : ℕ) :
    decideCode e h x = true ↔ consequences T x := by
  constructor
  · unfold decideCode
    split
    · rename_i φ hφ
      exact fun hs => ⟨φ, readSentence_sound hφ, (search_iff e h φ).1 hs⟩
    · simp
  · rintro ⟨φ, rfl, hp⟩
    simpa [decideCode] using (search_iff e h φ).2 hp

/-- Post's theorem for any computable family of sentence codes. -/
theorem computable_family (h : T.IsComplete) (he : REPred (consequences T))
    {α : Type} [Primcodable α] (f : α → L.Sentence)
    (hf : Computable fun a => (f a).code) :
    ComputablePred fun a => T ⊨ᵇ f a := by
  apply ComputablePred.computable_iff_re_compl_re'.2
  constructor
  · exact REPred.of_eq (p := fun a => consequences T (f a).code) (he.comp hf) fun a =>
      consequences_code (f a)
  · have hn : Computable fun a => (f a).not.code := by
      simp only [BoundedFormula.code_not]
      exact TauCeti.FormulaCode.primrec_not.to_comp.comp hf
    exact REPred.of_eq (p := fun a => consequences T (f a).not.code) (he.comp hn) fun a =>
      (consequences_code _).trans (h.models_not_iff _)

/-- An explicit computable list of all consequences, allowing repetitions. -/
structure Enumerator (T : L.Theory) where
  output : ℕ → ℕ
  computable : Computable output
  correct : ∀ x, (∃ k, output k = x) ↔ consequences T x

theorem re_iff_enumerator : REPred (consequences T) ↔ Nonempty (Enumerator T) := by
  let S := {x | consequences T x}
  have hne : S.Nonempty :=
    ⟨(⊤ : L.Sentence).code, (consequences_code _).mpr
      (Theory.models_sentence_iff.mpr fun M => Sentence.realize_top M)⟩
  constructor
  · intro he
    obtain ⟨f, hf, hr⟩ := REPred.exists_computable_range (S := S) he hne
    exact ⟨⟨f, hf, fun x => Set.ext_iff.mp hr x⟩⟩
  · rintro ⟨e⟩
    exact e.computable.rePred_mem_range.of_eq e.correct

/-- Scan a stream for the first occurrence of either code. -/
def scan (out : ℕ → ℕ) (yes no : ℕ) (done : ∃ k, out k = yes ∨ out k = no) : Bool :=
  decide (out (Nat.find done) = yes)

theorem Enumerator.terminates (e : Enumerator T) (h : T.IsComplete) (φ : L.Sentence) :
    ∃ k, e.output k = φ.code ∨ e.output k = φ.not.code := by
  rcases h.2 φ with hp | hn
  · obtain ⟨k, hk⟩ := (e.correct _).mpr ((consequences_code φ).mpr hp)
    exact ⟨k, .inl hk⟩
  · obtain ⟨k, hk⟩ := (e.correct _).mpr ((consequences_code φ.not).mpr hn)
    exact ⟨k, .inr hk⟩

/-- Decide entailment directly from the enumerator, without extracting a
program from an existence proof. -/
def Enumerator.search (e : Enumerator T) (h : T.IsComplete) (φ : L.Sentence) : Bool :=
  scan e.output φ.code φ.not.code (e.terminates h φ)

theorem Enumerator.search_iff (e : Enumerator T) (h : T.IsComplete) (φ : L.Sentence) :
    e.search h φ = true ↔ T ⊨ᵇ φ := by
  rw [Enumerator.search, scan, decide_eq_true_eq]
  constructor
  · exact fun hk => (consequences_code φ).mp ((e.correct _).mp ⟨_, hk⟩)
  · intro hp
    refine (Nat.find_spec (e.terminates h φ)).resolve_right fun hn => ?_
    exact (h.models_not_iff φ).mp ((consequences_code φ.not).mp
      ((e.correct _).mp ⟨_, hn⟩)) hp

/-- On all numbers, an effective syntax test also handles malformed inputs. -/
theorem computable_codes (h : T.IsComplete) (he : REPred (consequences T))
    (hs : ComputablePred fun x => ∃ φ : L.Sentence, φ.code = x) :
    ComputablePred (consequences T) := by
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨he, ?_⟩
  have hn : REPred fun x => consequences T (TauCeti.FormulaCode.not x) :=
    he.comp TauCeti.FormulaCode.primrec_not.to_comp
  apply (hs.not.to_re.or hn).of_eq
  intro x
  by_cases hx : ∃ φ : L.Sentence, φ.code = x
  · obtain ⟨φ, rfl⟩ := hx
    rw [← BoundedFormula.code_not, consequences_code, consequences_code, h.models_not_iff]
    simp
  · exact iff_of_true (.inl hx) (fun ⟨φ, hφ, _⟩ => hx ⟨φ, hφ⟩)

end VCSimpler.FO.EffectiveSearch
