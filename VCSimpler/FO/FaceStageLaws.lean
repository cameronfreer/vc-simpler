module

public import VCSimpler.FO.AuxiliaryAxioms
import VCSimpler.FO.FaceWeightLight

/-! # Unmarked finite laws on a union of embedded stages -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language

variable {ι : Type*} {A : ι → Type} [∀ i, lang.Structure (A i)]
  {M : Type} [lang.Structure M] (f : ∀ i, A i ↪[lang] M)

/-- A finite tuple of parameters lifts to one stage. Existential witnesses
therefore pass to the union along the same embedding. -/
theorem model_of_finite_cover
    (cover : ∀ S : Set M, S.Finite → ∃ i, S ⊆ Set.range (f i))
    {T : lang.Theory}
    (form : ∀ {σ : lang.Sentence}, σ ∈ T →
      ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls)
    (sat : ∀ i, A i ⊨ T) : M ⊨ T := by
  rw [Theory.model_iff]
  intro σ hσ
  obtain ⟨k, ψ, ex, rfl⟩ := form hσ
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  intro v
  obtain ⟨i, sub⟩ := cover (Set.range v) (Set.finite_range v)
  obtain ⟨w, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp sub
  have localSat := (Theory.model_iff _).mp (sat i) _ hσ
  rw [Sentence.Realize, BoundedFormula.realize_alls] at localSat
  have lifted := ex.realize_embedding (f i) (localSat w)
  rwa [Subsingleton.elim (f i ∘ (default : Empty → A i)) (default : Empty → M)] at lifted

/-- The full order laws, including density and the absence of endpoints,
are inherited independently of the remaining stage laws. -/
theorem stage_order (o : ∀ i, OrderLaws (A i))
    (cover : ∀ S : Set M, S.Finite → ∃ i, S ⊆ Set.range (f i)) : OrderLaws M :=
  (model_order_iff M).mp (model_of_finite_cover f cover orderTheory_forall_exists
    (fun i => (model_order_iff _).mpr (o i)))

/-- Every unmarked law survives the union. The three transfer clauses at
level n are available at height n+1 in each stage. -/
theorem stage_laws (o : ∀ i, OrderLaws (A i))
    (l : ∀ i h, FiniteLaws h (A i) MapBlockLaws)
    (cover : ∀ S : Set M, S.Finite → ∃ i, S ⊆ Set.range (f i)) :
    OrderLaws M ∧ ∀ h, FiniteLaws h M MapBlockLaws := by
  have ord := stage_order f o cover
  have nodes := (model_node_iff M).mp (model_of_finite_cover f cover nodeTheory_forall_exists
    (fun i => (model_node_iff _).mpr (l i 0).nodes))
  have weights := (model_weight_iff M).mp (model_of_finite_cover f cover weightTheory_forall_exists
    (fun i => (model_weight_iff _).mpr (l i 0).weights))
  have typing := (model_rowTyping_iff M).mp (model_of_finite_cover f cover rowTypingTheory_forall_exists
    (fun i => (model_rowTyping_iff _).mpr (l i 0).typing))
  have tables := (model_table_iff admitted M).mp (model_of_finite_cover f cover
    tableTheory_forall_exists (fun i => (model_table_iff admitted _).mpr (l i 0).tables))
  have maps := (model_map_iff M).mp (model_of_finite_cover f cover mapTheory_forall_exists
    (fun i => (model_map_iff _).mpr fun n _ => (l i (n+1)).maps n (Nat.lt_succ_self n)))
  have pair := (model_mapWeight_iff M).mp (model_of_finite_cover f cover mapWeightTheory_forall_exists
    (fun i => (model_mapWeight_iff _).mpr fun n _ => (l i (n+1)).mapWeights n (Nat.lt_succ_self n)))
  have blocks := (model_mapBlock_iff M).mp (model_of_finite_cover f cover mapBlockTheory_forall_exists
    (fun i => (model_mapBlock_iff _).mpr fun n _ => (l i (n+1)).blocks n (Nat.lt_succ_self n)))
  exact ⟨ord, fun h => ⟨finiteOrder ord h, nodes, weights, typing, tables,
    fun n _ _ => maps n, fun n _ _ => pair n, fun n _ _ => blocks n⟩⟩

end VCSimpler.FO.Auxiliary.FaceWeight
