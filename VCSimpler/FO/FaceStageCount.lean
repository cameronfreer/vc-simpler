module

public import VCSimpler.FO.WideCount
import VCSimpler.FO.WideInvariant

/-! # Sharp bounds on graph processes from realized deletion heights

For infinite μ, the heights μ.ord + β for β below the initial ordinal
of μ⁺ all have cardinality μ. Different heights give different processes,
even if the witnessing graphs have different carriers.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal Auxiliary

/-- A process with an infinite survivor system determines its deletion height. -/
theorem height_eq_of_mem_fibre {P : Process} {α β : Ordinal.{0}}
    (a : P ∈ WideCount.fibre α) (b : P ∈ WideCount.fibre β) : α = β := by
  obtain ⟨V,G,sat,hG,rfl⟩ := a
  obtain ⟨W,H,_,hH,eq⟩ := b
  exact hG.graphHeight.eq_of_potentialIso hH.graphHeight
    ((graphProcess_eq_iff sat).mp eq.symm).2

/-- It suffices to realize the heights of one prescribed infinite cardinality. -/
theorem height_process_embedding {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ) {S : Set Process}
    (hit : ∀ α : Ordinal.{0}, α.card = μ → ∃ P ∈ S, P ∈ WideCount.fibre α) :
    ∃ j : ↥(Set.Iio (Order.succ μ).ord) ↪ S,
      ∀ β, (j β).val ∈ WideCount.fibre (μ.ord + β.val) := by
  have size (β : Set.Iio (Order.succ μ).ord) : (μ.ord + β.val).card = μ := by
    rw [card_add,card_ord]
    exact Cardinal.add_eq_left inf (Ordinal.card_le_iff.mpr β.property)
  choose P mem level using fun β => hit _ (size β)
  refine ⟨⟨fun β => ⟨P β,mem β⟩,?_⟩,level⟩
  intro β γ eq
  have same : P β = P γ := congrArg Subtype.val eq
  exact Subtype.ext (add_left_cancel (height_eq_of_mem_fibre (level β)
    (same.symm ▸ level γ)))

theorem processes_card_ge_of_heights {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ) {S : Set Process}
    (hit : ∀ α : Ordinal.{0}, α.card = μ → ∃ P ∈ S, P ∈ WideCount.fibre α) :
    Cardinal.lift.{1} (Order.succ μ) ≤ #S := by
  obtain ⟨j,_⟩ := height_process_embedding inf hit
  simpa only [Ordinal.cardinalMk_Iio,card_ord] using mk_le_of_injective j.injective

/-- Exact count on one specified infinite vertex type. -/
theorem realizedProcessesOn_card_of_heights (V : Type) [Infinite V]
    (realize : ∀ α : Ordinal.{0}, ℵ₀ ≤ α.card → α.card ≤ 𝔠 → α.card ≤ #V →
      ∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
        InfiniteSystemAt G α) :
    #(realizedProcessesOn V) = Cardinal.lift.{1} (Order.succ (min #V 𝔠)) := by
  have inf : ℵ₀ ≤ min #V 𝔠 := le_min (aleph0_le_mk V) aleph0_le_continuum
  refine le_antisymm (realizedProcessesOn_card_le V) (processes_card_ge_of_heights inf ?_)
  intro α size
  obtain ⟨G,sat,sys⟩ := realize α (inf.trans_eq size.symm)
    (size.le.trans (min_le_right _ _)) (size.le.trans (min_le_left _ _))
  exact ⟨graphProcess G,⟨G,sat,rfl⟩,V,G,sat,sys,rfl⟩

variable (realize : ∀ (V : Type) [Infinite V], ∀ α : Ordinal.{0},
  ℵ₀ ≤ α.card → α.card ≤ 𝔠 → α.card ≤ #V →
    ∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
      InfiniteSystemAt G α)

include realize

/-- The same count holds when all vertex types of cardinality κ are allowed. -/
theorem realizedProcessesOfSize_card_of_heights {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) :
    #(realizedProcessesOfSize κ) = Cardinal.lift.{1} (Order.succ (min κ 𝔠)) := by
  let V := κ.ord.ToType
  have size : #V = κ := mk_ord_toType κ
  let _ : Infinite V := aleph0_le_mk_iff.mp (inf.trans_eq size.symm)
  have count := realizedProcessesOn_card_of_heights V (realize V)
  have sub := realizedProcessesOn_subset V
  rw [size] at count sub
  exact le_antisymm (realizedProcessesOfSize_card_le inf)
    (count.ge.trans (mk_le_mk_of_subset sub))

/-- Cardinality continuum already suffices for the global lower bound. -/
theorem realizedProcesses_card_of_heights :
    #(realizedProcesses Set.univ) = Order.succ 𝔠 := by
  have count := realizedProcessesOfSize_card_of_heights realize aleph0_le_continuum
  rw [min_self,Cardinal.lift_succ,Cardinal.lift_continuum] at count
  refine le_antisymm realizedProcesses_card_le (count.ge.trans (mk_le_mk_of_subset ?_))
  rintro _ ⟨V,G,sat,_,rfl⟩
  exact ⟨V,G,sat,Set.mem_univ _,rfl⟩

end VCSimpler.FO.TriangleGraph.Wide
