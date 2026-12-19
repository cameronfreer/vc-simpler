module

public import VCSimpler.FO.FaceStageSpectrum

/-! # Exact numbers of realized graph processes

The completed face construction realizes all infinite heights within the
cardinal bound. Countable witnesses also supply the finite heights.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal Auxiliary
open scoped Classical

/-- Exact number of processes on any one infinite carrier. -/
theorem realizedProcessesOn_card_eq (V : Type) [Infinite V] :
    #(realizedProcessesOn V) = Cardinal.lift.{1} (Order.succ (min #V 𝔠)) :=
  realizedProcessesOn_card_of_heights V (infinite_height V)

/-- Exact number on all carriers of the given infinite cardinality. -/
theorem realizedProcessesOfSize_card_eq {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) :
    #(realizedProcessesOfSize κ) = Cardinal.lift.{1} (Order.succ (min κ 𝔠)) :=
  realizedProcessesOfSize_card_of_heights (fun V _ => infinite_height V) inf

/-- All realized processes together have cardinality the successor of the continuum. -/
theorem realizedProcesses_univ_card_eq :
    #(realizedProcesses Set.univ) = Order.succ 𝔠 :=
  realizedProcesses_card_of_heights (fun V _ => infinite_height V)

/-- Deletion heights of the infinite systems on this carrier. -/
theorem height_on_iff (V : Type) [Infinite V] (α : Ordinal.{0}) :
    (∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
      InfiniteSystemAt G α) ↔ α.card ≤ min #V 𝔠 :=
  height_on_iff_of_heights V (infinite_height V) α

/-- Exact height multiplicity for infinite systems on one carrier. -/
theorem count_at_height_on_eq (V : Type) [Infinite V] (α : Ordinal.{0}) :
    Cardinal.mk ↥(realizedProcessesOn V ∩ WideCount.fibre α) =
      if α.card ≤ min #V 𝔠 then ℵ₀ else 0 :=
  count_at_height_on_of_heights V (infinite_height V) α

/-- Exact height multiplicity for infinite systems across all carriers. -/
theorem count_at_height_eq (α : Ordinal.{0}) :
    #(WideCount.fibre α) = if α.card ≤ 𝔠 then ℵ₀ else 0 := by
  split
  · rename_i small
    let V := (𝔠 : Cardinal.{0}).ord.ToType
    have size : #V = 𝔠 := mk_ord_toType _
    let _ : Infinite V := aleph0_le_mk_iff.mp (aleph0_le_continuum.trans_eq size.symm)
    obtain ⟨_,sat,h⟩ := (height_on_iff V α).mpr (le_min (small.trans_eq size.symm) small)
    exact le_antisymm (le_aleph0_iff_set_countable.mpr (WideCount.countable_at_height α))
      ((count_at_height_on sat h).ge.trans (mk_le_mk_of_subset Set.inter_subset_right))
  · rename_i big
    apply Cardinal.mk_eq_zero_iff.mpr
    refine ⟨?_⟩
    rintro ⟨_,_,_,_,h,_⟩
    exact big (h.graphHeight.card_le_min.trans (min_le_right _ _))

end VCSimpler.FO.TriangleGraph.Wide
