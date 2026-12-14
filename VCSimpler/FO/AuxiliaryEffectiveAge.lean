module

public import VCSimpler.FO.AuxiliaryAgeLimit
public import VCSimpler.FO.TriangleValidityDecision
public import VCSimpler.FO.AuxiliaryEffectiveAgeDiagram

/-! # Decidability of the graph age (Proposition 3.6)

The finite graph query reduces to a genuine sentence code, so even a
semidecision procedure for consequences suffices by completeness. We
also give an executable decider parametrized only by an axiom recognizer.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveAge

open FirstOrder FirstOrder.Language EffectiveSearch AgeProof
open scoped EffectiveSearch.Graph

/-- Agreement with the existential sentence used in the abstract age proof. -/
theorem consequence_iff (p : ℕ × ℕ) :
    graphTheory ⊨ᵇ sentence p ↔ graphTheory ⊨ᵇ ageSentence (graph p) := by
  obtain ⟨M⟩ := nat_model
  let := HubFormulas.model M.graph
  have : ℕ ⊨ graphTheory := M.satisfies
  rw [← graphTheory_isComplete.realize_sentence_iff _ ℕ,
    ← graphTheory_isComplete.realize_sentence_iff _ ℕ,
    realize_sentence M.graph, ageSentence_iff (G := M.graph) M.satisfies]
  exact (inAge_iff (G := M.graph) M.satisfies).symm

theorem inAge_iff_sentence (p : ℕ × ℕ) :
    InAge (graph p) ↔ graphTheory ⊨ᵇ sentence p :=
  inAge_iff_consequence.trans (consequence_iff p).symm

theorem reduction (p : ℕ × ℕ) :
    InAge (graph p) ↔ consequences graphTheory (sentenceCode p) := by
  rw [← code_sentence, consequences_code, inAge_iff_sentence]

/-- The same reduction on any finite adjacency matrix. -/
theorem reduction_mask {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    InAge G ↔ consequences graphTheory (sentenceCode (n, mask G)) := by
  rw [← reduction, graph_mask]

/-- The age is computable even given only semidecision of T-consequences. -/
theorem computable_of_re (h : REPred (consequences graphTheory)) :
    ComputablePred fun p => InAge (graph p) :=
  (computable_family graphTheory_isComplete h sentence primrec_sentence.to_comp).of_eq
    fun p => (inAge_iff_sentence p).symm

theorem computable_age (h : ComputablePred (consequences graphTheory)) :
    ComputablePred fun p => InAge (graph p) :=
  computable_of_re h.to_re

/-- The reduction as a single primitive recursive function on naturals. -/
def toSentenceCode (k : ℕ) := sentenceCode k.unpair

theorem primrec_toSentenceCode : Primrec toSentenceCode :=
  primrec_sentenceCode.comp Primrec.unpair

theorem reduction_nat (k : ℕ) :
    InAge (graph k.unpair) ↔ consequences graphTheory (toSentenceCode k) :=
  reduction k.unpair

/-- Single-number input, using the standard pairing of the size and bit mask. -/
theorem computable_nat (h : REPred (consequences graphTheory)) :
    ComputablePred fun k : ℕ => InAge (graph k.unpair) :=
  (computable_family graphTheory_isComplete h (fun k : ℕ => sentence k.unpair)
    (primrec_sentence.comp Primrec.unpair).to_comp).of_eq
      fun _ => (inAge_iff_sentence _).symm

/-- Using the graph validity enumeration, it suffices to enumerate the axioms. -/
theorem computable_of_axioms (ha : REPred (axiomCodes graphTheory)) :
    ComputablePred fun p => InAge (graph p) :=
  computable_of_re (GraphValidity.re_consequences ha)

/-- Evaluation using a supplied decision procedure on actual sentences. -/
@[instance_reducible]
def decider (d : DecidablePred (fun φ : HubFormulas.lang.Sentence => graphTheory ⊨ᵇ φ)) :
    DecidablePred fun p => InAge (graph p) :=
  fun p => @decidable_of_iff _ _ (inAge_iff_sentence p).symm (d (sentence p))

/-- Executable decision procedure for a finite graph with decidable adjacency. -/
def decideGraph (d : DecidablePred (fun φ : HubFormulas.lang.Sentence => graphTheory ⊨ᵇ φ))
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Decidable (InAge G) :=
  @decidable_of_iff _ (InAge (graph (n, mask G))) (by rw [graph_mask]) (decider d (n, mask G))

variable (a : Nat.Partrec.Code) (ha : ∀ x, axiomCodes graphTheory x ↔ (a.eval x).Dom)

/-- Specialization of the graph procedure to T. The theory occurs only
in the termination proof, so no implementation of the axiom set is needed. -/
def queryCode (c : ℕ) : Bool :=
  match readSentence HubFormulas.lang c with
  | some φ => GraphValidity.attempt a φ.code
      (Nat.find (GraphValidity.search_terminates a ha graphTheory_isComplete φ))
  | none => false

theorem queryCode_iff (c : ℕ) :
    queryCode a ha c = true ↔ consequences graphTheory c :=
  GraphValidity.decideNat_iff a ha graphTheory_isComplete c

theorem computable_queryCode : Computable (queryCode a ha) :=
  GraphValidity.computable_decideNat a ha graphTheory_isComplete

/-- Execute the graph validity search with an axiom recognizer. -/
def search (p : ℕ × ℕ) : Bool := queryCode a ha (sentenceCode p)

theorem search_iff (p : ℕ × ℕ) : search a ha p = true ↔ InAge (graph p) :=
  (queryCode_iff a ha _).trans (reduction p).symm

theorem computable_search : Computable (search a ha) :=
  (computable_queryCode a ha).comp primrec_sentenceCode.to_comp

end VCSimpler.FO.Auxiliary.EffectiveAge
