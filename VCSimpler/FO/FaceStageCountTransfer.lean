module

public import VCSimpler.FO.FaceStageCount
public import VCSimpler.FO.FaceMultiplicity
import VCSimpler.FO.HeightProcesses
import VCSimpler.FO.WideInvariant

/-! # Transfer of infinite-system heights and counts to a given carrier -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal TauCeti Auxiliary

variable {V W : Type} {α : Ordinal.{0}}

/-- Membership in a height fibre can be checked on any presenting model. -/
theorem graphProcess_mem_fibre_iff {G : SimpleGraph V}
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) :
    graphProcess G ∈ WideCount.fibre α ↔ InfiniteSystemAt G α := by
  refine ⟨?_, fun h => ⟨V,G,sat,h,rfl⟩⟩
  rintro ⟨W,H,h,sys,eq⟩
  let := HubFormulas.model H
  let := HubFormulas.model G
  have iso := ((graphProcess_eq_iff h).mp eq).2
  obtain ⟨β,t⟩ := WideCount.infinite_path_of_agree sat
    (potentialIso_iff_bfEquiv_all.mp iso _) sys
  rwa [sys.graphHeight.eq_of_potentialIso t.graphHeight iso]

/-- A realization on any smaller carrier suffices. -/
theorem infiniteSystemAt_on_larger {G : SimpleGraph W} (room : #W ≤ #V)
    (sat : letI := HubFormulas.model G; W ⊨ graphTheory) (sys : InfiniteSystemAt G α) :
    ∃ H : SimpleGraph V, (letI := HubFormulas.model H; V ⊨ graphTheory) ∧
      InfiniteSystemAt H α := by
  have mem : graphProcess G ∈ realizedProcessesOn V :=
    realizedProcessesOn_mono room ⟨_,sat,rfl⟩
  obtain ⟨H,h,eq⟩ := mem
  exact ⟨H,h,(graphProcess_mem_fibre_iff h).mp ⟨W,G,sat,sys,eq.symm⟩⟩

/-- Countable heights, including zero, require no new construction. -/
theorem infiniteSystemAt_on_of_lt_omega_one (V : Type) [Infinite V] (small : α < ω₁) :
    ∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
      InfiniteSystemAt G α := by
  obtain ⟨M,t,_⟩ := (terminal_grade_iff small 1 0).mpr (.inr one_ne_zero)
  exact infiniteSystemAt_on_larger (mk_nat.le.trans (aleph0_le_mk V)) M.satisfies t.infinite

/-- The total on a countably infinite carrier is unconditional. -/
theorem realizedProcessesOn_card_countable (V : Type) [Infinite V] [Countable V] :
    #(realizedProcessesOn V) = ℵ₁ := by
  have upper := realizedProcessesOn_card_le V
  rw [mk_eq_aleph0 V,min_eq_left aleph0_le_continuum,Cardinal.lift_succ,
    Cardinal.lift_aleph0,succ_aleph0] at upper
  exact le_antisymm upper (countable_rank_processes_card.ge.trans
    (mk_le_mk_of_subset (countable_rank_subset V)))

variable (V : Type) [Infinite V] (realize : ∀ α : Ordinal.{0},
  ℵ₀ ≤ α.card → α.card ≤ 𝔠 → α.card ≤ #V →
    ∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
      InfiniteSystemAt G α)

include realize

/-- The complete height spectrum of the infinite systems on this carrier. -/
theorem height_on_iff_of_heights (α : Ordinal.{0}) :
    (∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
      InfiniteSystemAt G α) ↔ α.card ≤ min #V 𝔠 := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.graphHeight.card_le_min
  intro fit
  rcases le_total ℵ₀ α.card with inf | small
  · exact realize α inf (fit.trans (min_le_right _ _)) (fit.trans (min_le_left _ _))
  rw [Ordinal.card_le_iff,succ_aleph0,ord_aleph] at small
  exact infiniteSystemAt_on_of_lt_omega_one V small

/-- Each admissible height contributes exactly countably many processes.
Outside this range the fibre on this carrier is empty. -/
theorem count_at_height_on_of_heights (α : Ordinal.{0}) :
    Cardinal.mk ↥(realizedProcessesOn V ∩ WideCount.fibre α) =
      if α.card ≤ min #V 𝔠 then ℵ₀ else 0 := by
  split
  · rename_i fit
    obtain ⟨_,sat,h⟩ := (height_on_iff_of_heights V realize α).mpr fit
    exact count_at_height_on sat h
  · rename_i big
    apply Cardinal.mk_eq_zero_iff.mpr
    refine ⟨?_⟩
    rintro ⟨P,⟨G,sat,rfl⟩,mem⟩
    exact big ((graphProcess_mem_fibre_iff sat).mp mem).graphHeight.card_le_min

end VCSimpler.FO.TriangleGraph.Wide
