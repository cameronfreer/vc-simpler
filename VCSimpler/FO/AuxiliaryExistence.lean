module

public import VCSimpler.FO.AuxiliaryMarking
public import VCSimpler.FO.AuxiliaryOrderStep

/-! # Auxiliary consistency from unmarked finite amalgamation

The starting diagrams, order insertions and finite paths require no
amalgamation assumption. Only the realization of S5 uses it. -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Cardinal

/-- The finite unmarked extension step suffices for all of S1–S5. -/
theorem theory_isSatisfiable (am : Construction.Amalgamation) : theory.IsSatisfiable :=
  Construction.satisfiable_of_steps (fun h _ => Construction.Seed.stage h)
    Construction.OrderStep.steps am

/-- A countably infinite model with the prescribed underlying set. -/
theorem exists_nat_model (am : Construction.Amalgamation) :
    ∃ _ : lang.Structure ℕ, ℕ ⊨ theory := by
  obtain ⟨M⟩ := theory_isSatisfiable am
  have : Countable lang.Symbols := by
    unfold Language.Symbols
    have : ∀ n, Countable (lang.Functions n) := fun _ => inferInstanceAs (Countable Empty)
    infer_instance
  have small : lang.card ≤ ℵ₀ := Cardinal.mk_le_aleph0
  obtain ⟨N,eq⟩ := Theory.exists_model_card_eq (T := theory)
    ⟨M,infinite M M.is_model⟩ (ℵ₀ : Cardinal.{0}) le_rfl (by simpa using small)
  obtain ⟨e⟩ := Cardinal.eq.mp (eq.trans Cardinal.mk_nat.symm)
  let str : lang.Structure ℕ := e.inducedStructure
  exact ⟨str,(e.inducedStructureEquiv.toElementaryEmbedding.theory_model_iff theory).mp N.is_model⟩

/-- Present the countable model as an actual countable graph. -/
theorem exists_graph_model (am : Construction.Amalgamation) :
    ∃ G : SimpleGraph (TriangleGraph.Frame.Vertex ℕ),
      letI := HubFormulas.model G
      TriangleGraph.Frame.Vertex ℕ ⊨ graphTheory := by
  obtain ⟨str,h⟩ := exists_nat_model am
  obtain ⟨G,_,g⟩ := TriangleGraph.present_model theory ℕ h
  exact ⟨G,g⟩

theorem graphTheory_isSatisfiable (am : Construction.Amalgamation) :
    graphTheory.IsSatisfiable := by
  obtain ⟨G,h⟩ := exists_graph_model am
  let := HubFormulas.model G
  exact ⟨Theory.ModelType.of graphTheory (TriangleGraph.Frame.Vertex ℕ)⟩

end VCSimpler.FO.Auxiliary
