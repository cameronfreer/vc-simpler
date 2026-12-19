module

public import VCSimpler.FO.TriangleEffectiveTestsGraph
public import VCSimpler.FO.TriangleEffectivePositiveAxioms

/-! # Transfer from any enumerable presentations of S and the T3 requests -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open scoped Auxiliary.EffectiveDiagram
open EffectiveSearch (axiomCodes consequences)

variable {S : Auxiliary.lang.Theory} {R : lang.Theory}

theorem model_t2_decode_iff (S : Auxiliary.lang.Theory) {V : Type} (G : SimpleGraph V) :
    letI := model G
    letI := T2.decode Auxiliary.lang G
    V ⊨ T2.axioms S ↔ V ⊨ exclusiveTheory ∧ {v // Owner G v} ⊨ S := by
  let := model G
  let := T2.decode Auxiliary.lang G
  have own (a : V) : Owner G a ↔ ∃ x : {a // Owner G a}, a = x.val :=
    ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,fun ⟨x,hx⟩ => hx.symm ▸ x.property⟩
  rw [model_exclusiveTheory_iff, Theory.model_iff, Theory.model_iff]
  have e (φ : Auxiliary.lang.Sentence) :
      V ⊨ T2.sentence φ ↔ {v // Owner G v} ⊨ φ :=
    T2.realize_sentence Subtype.val_injective own (fun _ _ => Iff.rfl) φ
  constructor
  · intro h
    exact ⟨fun n R => h _ (.inl ⟨n,R,rfl⟩),
      fun φ hφ => (e φ).mp (h _ (.inr ⟨φ,hφ,rfl⟩))⟩
  · rintro ⟨a,b⟩ _ (⟨n,R,rfl⟩ | ⟨φ,hφ,rfl⟩)
    · exact a n R
    · exact (e φ).mpr (b φ hφ)

/-- The auxiliary axiomatization can use a different ordering of each finite
conjunction. Only equivalence on nonempty models is needed. -/
theorem model_graph_iff (same : ∀ (X : Type) [Auxiliary.lang.Structure X] [Nonempty X],
    X ⊨ S ↔ X ⊨ Auxiliary.theory) (hr : PresentsT3 R)
    (V : Type) [M : lang.Structure V] [Nonempty V] :
    V ⊨ compiledTheory S R ↔ V ⊨ Auxiliary.graphTheory := by
  rw [model_compiledTheory_iff S hr, Auxiliary.graphTheory]
  by_cases h : V ⊨ simpleAxioms
  · obtain ⟨G,e⟩ := exists_graph_model V h
    subst M
    rw [TriangleGraph.model_iff,TriangleGraph.model_iff]
    refine and_congr_right fun law => and_congr_left fun _ => ?_
    let := T2.decode Auxiliary.lang G
    have : Nonempty {v // Owner G v} := by
      obtain ⟨x⟩ := ‹Nonempty V›
      obtain ⟨y,z,t⟩ := law.cover x
      rcases (law.unique t).1 with o|o|o <;> exact ⟨⟨_,o⟩⟩
    rw [model_t2_decode_iff,model_t2_decode_iff,same]
  · simp [TriangleGraph.theory,Theory.model_union_iff,h]

theorem re_graph_consequences
    (same : ∀ (X : Type) [Auxiliary.lang.Structure X] [Nonempty X], X ⊨ S ↔ X ⊨ Auxiliary.theory)
    (hr : PresentsT3 R) (s : REPred (axiomCodes S)) (r : REPred (axiomCodes R)) :
    REPred (consequences Auxiliary.graphTheory) :=
  Auxiliary.graphTheory_re_of_presentation (fun V _ _ => model_graph_iff same hr V)
    (re_compiledTheory s r)


end VCSimpler.FO.TriangleGraph.EffectiveTests
