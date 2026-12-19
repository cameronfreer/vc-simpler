module

public import VCSimpler.FO.AuxiliaryCofinalLimit
public import VCSimpler.FO.AuxiliaryConsistency

/-! # A countable model with cofinal thresholds

Present one countable model in successively larger finite reducts.
At step x the element x enters a retained sort, and for an order
element the next constant bounds it. Both facts persist in the limit.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

/-- The construction needs only one countable model of the axioms.
It gives explicit height bounds in the new presentation on ℕ. -/
theorem Laws.cofinal_presentation {M : Type} [lang.Structure M] [Countable M]
    (A : Laws M) :
    ∃ _ : lang.Structure ℕ, ∃ L : Laws ℕ,
      ∀ x, Retained (x+2) x ∧ ¬ Below (L.order.value (x+2)) x := by
  have : Infinite M := infinite M ((model_iff M).mpr A)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ M) := nonempty_equiv_of_countable
  obtain ⟨D,hD⟩ := Cofinal.scheduled A e
  let _ := D.model
  refine ⟨D.model,D.laws A,fun x => ⟨D.retained (x+1) x (hD x).1,?_⟩⟩
  intro lt
  have low := (D.below (x+1) _ _).mpr lt
  rw [D.value A (x+1) (i := x+2) le_rfl] at low
  exact (hD x).2 low

/-- The cofinal model can have no unused elements. -/
theorem exists_cofinal_model_named (am : Construction.Amalgamation) :
    ∃ _ : lang.Structure ℕ, ∃ L : Laws ℕ, L.order.Cofinal ∧ ∀ x : ℕ, ∃ s, InSort s x := by
  obtain ⟨str,h⟩ := exists_nat_model am
  obtain ⟨u,L,all⟩ := ((model_iff _).mp h).cofinal_presentation
  refine ⟨u,L,fun x _ => ⟨x+2,(all x).2⟩,fun x => ?_⟩
  rcases (all x).1 with o | ⟨i,_,n⟩ | ⟨i,_,v⟩
  · exact ⟨.order,o⟩
  · exact ⟨.nodes i,n⟩
  · exact ⟨.vertices i,v⟩

/-- Cofinality from finite unmarked amalgamation. -/
theorem exists_cofinal_model (am : Construction.Amalgamation) :
    ∃ _ : lang.Structure ℕ, ∃ L : Laws ℕ, L.order.Cofinal := by
  obtain ⟨u,L,c,_⟩ := exists_cofinal_model_named am
  exact ⟨u,L,c⟩

/-- The countable model needed to construct a path realizing a system. -/
theorem cofinal_model : ∃ _ : lang.Structure ℕ, ∃ L : Laws ℕ, L.order.Cofinal :=
  exists_cofinal_model Construction.amalgamation

/-- The same existence statement with every element in a named sort. -/
theorem cofinal_model_named :
    ∃ _ : lang.Structure ℕ, ∃ L : Laws ℕ, L.order.Cofinal ∧ ∀ x : ℕ, ∃ s, InSort s x :=
  exists_cofinal_model_named Construction.amalgamation

end VCSimpler.FO.Auxiliary
