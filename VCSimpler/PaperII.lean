module

public import VCSimpler.ModelCode
public import VCSimpler.StoppingTime
public import VCSimpler.Acyclic

/-! # Paper II on the space of models of Coding.sentence

These statements have no hypotheses on lifted receivers. They connect the
quotient invariant, the graph and the rank test for the degree calculation.
-/

@[expose] public section

namespace VCSimpler.Reading

open Ordinal TauCeti TauCeti.RelationalConfiguration

theorem model_forest (c : BaseModel) :
    (@underlying ℕ c.val.toStructure).IsAcyclic := by
  let := c.val.toStructure
  obtain ⟨_,r,_⟩ := code_spec c
  exact forest_acyclic r

theorem model_stopping_time (c : BaseModel) :
    let := c.val.toStructure
    ∃ τ : Ordinal.{0},
      IsLeast {α | ∀ x : ℕ, Survives α x ↔ Survives (Order.succ α) x} τ ∧
      τ / ω = height ⟦c⟧ := by
  let := c.val.toStructure
  obtain ⟨_,r,h⟩ := code_spec c
  exact ⟨_,first_stationary r h,
    (height_from_stopping_time r h (first_stationary r h)).trans (census_stage _)⟩

/-- The test at α is directly on the graph of the given presentation.
At a fixed point of multiplication by ω the ordinal bound in RankCut
is just α. No oracle or effective-set-theory axioms are used. -/
theorem model_rank_test (c : BaseModel) (α : Ordinal.{0}) :
    @RankCut ℕ c.val.toStructure α ↔
    height ⟦c⟧ < α ∨ (height ⟦c⟧ = α ∧ (code ⟦c⟧).record = .inr ⊤) := by
  let := c.val.toStructure
  obtain ⟨_,r,h⟩ := code_spec c
  rw [rankCut_iff r h,show (code ⟦c⟧).stage = height ⟦c⟧ from census_stage _]

/-- Among presentations passing the bound, all models reaching α
belong to the very same actual isomorphism class. -/
theorem unique_at_cut {c d : BaseModel} {α : Ordinal.{0}}
    (a : @RankCut ℕ c.val.toStructure α) (b : @RankCut ℕ d.val.toStructure α)
    (hc : α ≤ height ⟦c⟧) (hd : α ≤ height ⟦d⟧) : (⟦c⟧ : BaseType) = ⟦d⟧ := by
  obtain ⟨e,u⟩ := ((model_rank_test c α).mp a).resolve_left hc.not_gt
  obtain ⟨f,v⟩ := ((model_rank_test d α).mp b).resolve_left hd.not_gt
  apply code_bijective.injective
  have h : (code ⟦c⟧).stage = (code ⟦d⟧).stage :=
    ((census_stage ⟦c⟧).trans e).trans ((census_stage ⟦d⟧).trans f).symm
  exact ModelCode.ext h (u.trans v.symm)

end VCSimpler.Reading
