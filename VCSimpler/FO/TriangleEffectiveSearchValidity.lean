module

public import VCSimpler.FO.TriangleEffectiveSearchFinite

/-! # Reduction to pure first-order validity

At each stage, prepend the axioms seen so far to the query as implications.
This only requires a single recognizer for logical validity. No assumption
about malformed codes is needed when the input is a sentence.
-/

@[expose] public section

namespace VCSimpler.FO.EffectiveSearch

open FirstOrder FirstOrder.Language
open Nat.Partrec (Code)

variable {L : Language} [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)]
  {T : L.Theory}

/-- Axiom codes seen by a given time bound, in increasing order. -/
def batch (c : Code) (s : ℕ) : List ℕ :=
  (List.range s).filterMap fun n => if hit c n s then some n else none

private theorem mem_batch (c : Code) (s n : ℕ) : n ∈ batch c s ↔ n ∈ c.domStage s := by
  rw [batch, List.mem_filterMap]
  constructor
  · rintro ⟨m, _, hm⟩
    split at hm <;> try contradiction
    cases Option.some.inj hm
    exact Code.mem_domStage.mpr (by assumption)
  · intro hn
    exact ⟨n, List.mem_range.mpr (Finset.mem_range.mp (c.domStage_subset_range s hn)),
      ite_eq_left (Code.mem_domStage.mp hn)⟩

/-- Code of the query with the current batch of axioms as hypotheses. -/
def query (c : Code) (p : ℕ × ℕ) : ℕ :=
  (batch c p.2).foldr TauCeti.FormulaCode.imp p.1

theorem primrec_query (c : Code) : Primrec (query c) := by
  have hb : Primrec (batch c) := by
    apply Primrec.listFilterMap Primrec.list_range
    have hd : Primrec fun p : ℕ × ℕ => hit c p.2 p.1 :=
      Code.primrec₂_evaln_isSome.comp ((Primrec.const c).pair Primrec.fst) Primrec.snd
    exact (Primrec.ite (Primrec.eq.comp hd (Primrec.const true))
      (Primrec.option_some_iff.mpr Primrec.snd) (Primrec.const none)).to₂
  exact Primrec.list_foldr (h := fun _ p => TauCeti.FormulaCode.imp p.1 p.2)
    (hb.comp Primrec.snd) Primrec.fst
    (TauCeti.FormulaCode.primrec₂_imp.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

private theorem lift_batch (l : List ℕ) (h : ∀ n ∈ l, axiomCodes T n) :
    ∃ a : List L.Sentence, a.map BoundedFormula.code = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons n l ih =>
    obtain ⟨φ, _, rfl⟩ := h n List.mem_cons_self
    obtain ⟨a, ha⟩ := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    exact ⟨φ :: a, by rw [List.map_cons, ha]⟩

private theorem chain_code (l : List L.Sentence) (φ : L.Sentence) :
    (l.map BoundedFormula.code).foldr TauCeti.FormulaCode.imp φ.code =
      (l.foldr (fun ψ θ => ψ.imp θ) φ).code := by
  induction l with
  | nil => rfl
  | cons ψ l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    exact (BoundedFormula.code_imp _ _).symm

omit [Encodable (Σ i, L.Functions i)] [Encodable (Σ i, L.Relations i)] in
private theorem chain_realize (l : List L.Sentence) (φ : L.Sentence)
    (M : Type*) [L.Structure M] :
    M ⊨ l.foldr (fun ψ θ => ψ.imp θ) φ ↔ (∀ ψ ∈ l, M ⊨ ψ) → M ⊨ φ := by
  induction l with
  | nil => simp
  | cons ψ l ih =>
    rw [List.foldr_cons, Sentence.realize_imp, ih]
    simp only [List.forall_mem_cons, and_imp]

theorem query_iff (c : Code) (hc : ∀ x, axiomCodes T x ↔ (c.eval x).Dom)
    (φ : L.Sentence) (s : ℕ) :
    consequences (∅ : L.Theory) (query c (φ.code, s)) ↔
      finiteConsequence L (Finset.equivBitIndices.symm (c.domStage s), φ.code) := by
  obtain ⟨l, hl⟩ := lift_batch (T := T) (batch c s) fun n hn =>
    (hc n).mpr (Code.exists_mem_domStage_iff.mp ⟨s, (mem_batch c s n).mp hn⟩)
  have mem (ψ : L.Sentence) : ψ.code ∈ c.domStage s ↔ ψ ∈ l := by
    rw [← mem_batch, ← hl]
    simp
  simp only [query, ← hl, chain_code, finiteConsequence, premises,
    Equiv.apply_symm_apply, consequences_code]
  constructor
  · intro h
    apply Theory.models_sentence_iff.mpr
    intro M
    apply (chain_realize l φ M).mp (h.realize_sentence M)
    exact fun ψ hψ => Theory.realize_sentence_of_mem {θ : L.Sentence | θ.code ∈ c.domStage s}
      ((mem ψ).mpr hψ)
  · intro h
    apply Theory.models_sentence_iff.mpr
    intro M
    apply (chain_realize l φ M).mpr
    intro hm
    have : M ⊨ ({θ : L.Sentence | θ.code ∈ c.domStage s} : L.Theory) :=
      (Theory.model_iff _).mpr fun ψ hψ => hm ψ ((mem ψ).mp hψ)
    exact h.realize_sentence M

/-- Logical validity and the axioms suffice to semidecide entailment on every
computably indexed family of genuine sentences. -/
theorem re_family_of_validity (hv : REPred (consequences (∅ : L.Theory)))
    (ha : REPred (axiomCodes T)) {α : Type} [Primcodable α] (f : α → L.Sentence)
    (hf : Computable fun a => (f a).code) : REPred fun a => T ⊨ᵇ f a := by
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp ha
  have hs : REPred fun p : α × ℕ =>
      consequences (∅ : L.Theory) (query c ((f p.1).code, p.2)) :=
    hv.comp ((primrec_query c).to_comp.comp ((hf.comp Computable.fst).pair Computable.snd))
  apply (REPred.exists hs).of_eq
  intro a
  rw [← consequences_code, consequences_iff_stage c hc]
  exact exists_congr fun s => query_iff c hc (f a) s

/-- Decidability from an enumeration of axioms and a language-wide enumeration
of logical validities. -/
theorem computable_of_validity (h : T.IsComplete) (hv : REPred (consequences (∅ : L.Theory)))
    (ha : REPred (axiomCodes T)) {α : Type} [Primcodable α] (f : α → L.Sentence)
    (hf : Computable fun a => (f a).code) : ComputablePred fun a => T ⊨ᵇ f a := by
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨re_family_of_validity hv ha f hf, ?_⟩
  have hn : Computable fun a => (f a).not.code := by
    simp only [BoundedFormula.code_not]
    exact TauCeti.FormulaCode.primrec_not.to_comp.comp hf
  exact (re_family_of_validity hv ha (fun a => (f a).not) hn).of_eq fun a =>
    h.models_not_iff (f a)

/-- One search step. Pairing keeps the axiom stage fixed while allowing
arbitrarily long proof searches from that stage. -/
def proofAt (a v : Code) (x k : ℕ) : Bool :=
  hit v (query a (x, k.unpair.1)) k.unpair.2

theorem proofAt_iff (v : Recognizer (∅ : L.Theory)) (a : Code)
    (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom) (φ : L.Sentence) :
    (∃ k, proofAt a v.program φ.code k = true) ↔ T ⊨ᵇ φ := by
  have hv (y : ℕ) : (∃ s, hit v.program y s = true) ↔ consequences (∅ : L.Theory) y := by
    rw [v.correct, Part.dom_iff_mem]
    simp only [hit, Option.isSome_iff_exists, Code.evaln_complete, Option.mem_def]
    exact exists_comm
  rw [← consequences_code, consequences_iff_stage a ha]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k.unpair.1, (query_iff a ha φ _).mp ((hv _).mp ⟨k.unpair.2, hk⟩)⟩
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht⟩ := (hv _).mpr ((query_iff a ha φ s).mpr hs)
    exact ⟨Nat.pair s t, by simpa only [proofAt, Nat.unpair_pair] using ht⟩

theorem proofs_terminate (v : Recognizer (∅ : L.Theory)) (a : Code)
    (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom) (h : T.IsComplete) (φ : L.Sentence) :
    ∃ k, proofAt a v.program φ.code k = true ∨ proofAt a v.program φ.not.code k = true := by
  rcases h.2 φ with hp | hn
  · obtain ⟨k, hk⟩ := (proofAt_iff v a ha φ).mpr hp
    exact ⟨k, .inl hk⟩
  · obtain ⟨k, hk⟩ := (proofAt_iff v a ha φ.not).mpr hn
    exact ⟨k, .inr hk⟩

/-- Executable decision procedure whose only program inputs are recognizers
for pure logical validity and for the axioms. -/
def searchAxioms (v : Recognizer (∅ : L.Theory)) (a : Code)
    (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom) (h : T.IsComplete) (φ : L.Sentence) : Bool :=
  proofAt a v.program φ.code (Nat.find (proofs_terminate v a ha h φ))

theorem searchAxioms_iff (v : Recognizer (∅ : L.Theory)) (a : Code)
    (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom) (h : T.IsComplete) (φ : L.Sentence) :
    searchAxioms v a ha h φ = true ↔ T ⊨ᵇ φ := by
  refine ⟨fun hs => (proofAt_iff v a ha φ).mp ⟨_, hs⟩, fun hp => ?_⟩
  refine (Nat.find_spec (proofs_terminate v a ha h φ)).resolve_right fun hn => ?_
  exact (h.models_not_iff φ).mp ((proofAt_iff v a ha φ.not).mp ⟨_, hn⟩) hp

end VCSimpler.FO.EffectiveSearch
