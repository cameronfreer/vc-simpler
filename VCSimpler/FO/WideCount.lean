module

public import VCSimpler.FO.WideCountExceptional
import VCSimpler.FO.WideStrategy
import VCSimpler.FO.WidePotentialPath

/-! # Cardinal upper bounds for realized graph processes

The global bound is the successor of the continuum. At size κ the
bound is the successor of the smaller of κ and the continuum.
The lift in the size bound places the cardinal in the universe of processes.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder Cardinal Auxiliary TriangleGraph TriangleGraph.Wide
open scoped Classical

namespace WideCount

attribute [local instance] LabelRead.decoded LabelRead.centerDec

/-- The strategy with partial order maps removes any restriction on the
order sorts of the two models being compared. -/
theorem pathClassification : PathClassification := by
  intro V W G H g k unused A B c d p q hp hq _ _ α hs ht grade low
  exact WidePotential.potential_of_strategy g k unused (WideOrder.strategy c d hp hq)
    (WidePotential.BlockBF.of_grade_low hs ht grade low)

/-- At most countably many processes at each fixed deletion height of
infinite systems, with the graph carrier and unused count allowed to vary. -/
theorem countable_at_height (α : Ordinal.{0}) : (fibre α).Countable :=
  countable_fibre pathClassification α

/-- For this bound the carrier restriction need only hold for one
presentation of each process. -/
theorem card_le {S : Set Process} {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ)
    (cover : ∀ P ∈ S, ∃ (V : Type) (G : SimpleGraph V),
      (letI := HubFormulas.model G; V ⊨ graphTheory) ∧ min #V 𝔠 ≤ μ ∧ graphProcess G = P) :
    #S ≤ Cardinal.lift.{1} (Order.succ μ) := by
  have sub : S ⊆ bounded μ ∪ exceptional := by
    intro P hP
    obtain ⟨V,G,sat,le,rfl⟩ := cover P hP
    by_cases sys : ∃ α, InfiniteSystemAt G α
    · obtain ⟨α,height⟩ := sys
      exact .inl ⟨α,height.graphHeight.card_le_min.trans le,V,G,sat,height,rfl⟩
    · exact .inr ⟨V,G,sat,sys,rfl⟩
  have big : ℵ₀ ≤ Cardinal.lift.{1} (Order.succ μ) := by
    rw [← Cardinal.lift_aleph0.{1,0},Cardinal.lift_le]
    exact inf.trans (Order.le_succ _)
  exact (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans
    (add_le_of_le big (card_bounded_le pathClassification inf)
      ((le_aleph0_iff_set_countable.mpr countable_exceptional).trans big)))

end WideCount

namespace TriangleGraph.Wide

/-- Processes realized on graphs with a prescribed cardinality. -/
def realizedProcessesOfSize (κ : Cardinal.{0}) : Set Process :=
  {P | ∃ (V : Type) (G : SimpleGraph V), (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
    #V = κ ∧ graphProcess G = P}

/-- Processes realized on one specified vertex type. -/
def realizedProcessesOn (V : Type) : Set Process :=
  {P | ∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧ graphProcess G = P}

theorem realizedProcessesOn_subset (V : Type) :
    realizedProcessesOn V ⊆ realizedProcessesOfSize #V := by
  rintro _ ⟨G,sat,rfl⟩
  exact ⟨V,G,sat,rfl,rfl⟩

/-- All graph carriers of size κ together satisfy the same upper bound. -/
theorem realizedProcessesOfSize_card_le {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) :
    #(realizedProcessesOfSize κ) ≤ Cardinal.lift.{1} (Order.succ (min κ 𝔠)) := by
  apply WideCount.card_le (le_min inf aleph0_le_continuum)
  rintro _ ⟨V,G,sat,rfl,rfl⟩
  exact ⟨V,G,sat,le_rfl,rfl⟩

theorem realizedProcessesOn_card_le (V : Type) [Infinite V] :
    #(realizedProcessesOn V) ≤ Cardinal.lift.{1} (Order.succ (min #V 𝔠)) :=
  (mk_le_mk_of_subset (realizedProcessesOn_subset V)).trans
    (realizedProcessesOfSize_card_le (aleph0_le_mk V))

/-- An injection into the initial ordinal of the bounding cardinal. -/
theorem realizedProcessesOfSize_embedding {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) :
    Nonempty (↥(realizedProcessesOfSize κ) ↪ (Order.succ (min κ 𝔠)).ord.ToType) := by
  apply Cardinal.lift_mk_le'.mp
  rw [Cardinal.lift_uzero,Cardinal.mk_toType,Cardinal.card_ord]
  exact realizedProcessesOfSize_card_le inf

/-- Across all carriers, with no restriction on the process rank. -/
theorem realizedProcesses_card_le :
    #(realizedProcesses Set.univ) ≤ Order.succ 𝔠 := by
  suffices #(realizedProcesses Set.univ) ≤ Cardinal.lift.{1} (Order.succ (𝔠 : Cardinal.{0})) by
    rwa [Cardinal.lift_succ,Cardinal.lift_continuum] at this
  apply WideCount.card_le aleph0_le_continuum
  rintro _ ⟨V,G,sat,_,rfl⟩
  exact ⟨V,G,sat,min_le_right _ _,rfl⟩

theorem realizedProcesses_embedding :
    Nonempty (↥(realizedProcesses Set.univ) ↪ (Order.succ (𝔠 : Cardinal.{0})).ord.ToType) := by
  apply Cardinal.lift_mk_le'.mp
  rw [Cardinal.lift_uzero,Cardinal.mk_toType,Cardinal.card_ord,Cardinal.lift_succ,
    Cardinal.lift_continuum]
  exact realizedProcesses_card_le

end TriangleGraph.Wide

end VCSimpler.FO
