module

public import VCSimpler.FO.FaceTailMarginal
public import VCSimpler.FO.FaceStageCountExact

/-! # Full graph processes below a cut

Every infinite rank in range contributes countably many processes.
The rank projection covers the initial segment apart from finite ordinals.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Cardinal Ordinal
open scoped ENat

private theorem count_below {δ : Ordinal.{0}} (h : ω < δ)
    {S : Set Process} {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ)
    (size : #S ≤ Cardinal.lift.{1} (Order.succ μ))
    (hit : ∀ θ : Ordinal.{0}, ω ≤ θ → θ.card ≤ μ →
      Cardinal.mk ↥(S ∩ realizedProcesses {θ}) = ℵ₀) :
    Cardinal.mk ↥(S ∩ realizedProcesses (Set.Iio δ)) =
      min (Cardinal.lift.{1} δ.card) (Cardinal.lift.{1} (Order.succ μ)) := by
  let P := S ∩ realizedProcesses (Set.Iio δ)
  have sub {θ : Ordinal.{0}} (lt : θ < δ) : S ∩ realizedProcesses {θ} ⊆ P := by
    rintro _ ⟨mem,V,G,sat,eq,rfl⟩
    exact ⟨mem,V,G,sat,(Set.mem_singleton_iff.mp eq).trans_lt lt,rfl⟩
  have large : ℵ₀ ≤ #P :=
    (hit ω le_rfl (card_omega0.le.trans inf)).ge.trans (mk_le_mk_of_subset (sub h))
  refine le_antisymm (le_min ?_ ((mk_le_mk_of_subset Set.inter_subset_left).trans size)) ?_
  · let f (i : Set.Iio δ) := realizedProcesses {i.val}
    have cover : P ⊆ ⋃ i, f i := by
      rintro _ ⟨_,V,G,sat,lt,rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨_,lt⟩,V,G,sat,rfl,rfl⟩
    have big : ℵ₀ ≤ Cardinal.lift.{1} δ.card := by
      rw [← Cardinal.lift_aleph0.{1,0}, Cardinal.lift_le]
      exact aleph0_le_card.mpr h.le
    exact (mk_le_mk_of_subset cover).trans ((mk_iUnion_le f).trans
      (Cardinal.mul_le_of_le big (cardinalMk_Iio δ).le
        (ciSup_le' fun i => (count_processes_le i.val).trans big)))
  · let η := min δ (Order.succ μ).ord
    have cover : Set.Iio η ⊆ Set.Iio ω ∪ Sigma.fst '' P := by
      intro θ ht
      rcases lt_or_ge θ ω with lt | ge
      · exact .inl lt
      have fit := lt_min_iff.mp (show θ < min δ (Order.succ μ).ord from ht)
      obtain ⟨p,mem⟩ := mk_ne_zero_iff.mp
        ((hit θ ge (Ordinal.card_le_iff.mpr fit.2)).trans_ne aleph0_ne_zero)
      refine .inr ⟨p,sub fit.1 mem,?_⟩
      obtain ⟨_,V,G,sat,eq,rfl⟩ := mem
      exact Set.mem_singleton_iff.mp eq
    have bound : #(Set.Iio η) ≤ #P :=
      (mk_le_mk_of_subset cover).trans ((mk_union_le _ _).trans
        (Cardinal.add_le_of_le large
          (by rw [cardinalMk_Iio,card_omega0,Cardinal.lift_aleph0]; exact large)
          mk_image_le))
    rwa [cardinalMk_Iio,show η = min δ (Order.succ μ).ord from rfl,
      card_monotone.map_min,card_ord,Cardinal.lift_min] at bound

/-- The exact number of realized processes of rank strictly below any cut above ω. -/
theorem realizedProcesses_Iio_card {δ : Ordinal.{0}} (h : ω < δ) :
    #(realizedProcesses (Set.Iio δ)) =
      min (Cardinal.lift.{1} δ.card) (Order.succ 𝔠) := by
  have inter (s : Set Ordinal.{0}) :
      realizedProcesses Set.univ ∩ realizedProcesses s = realizedProcesses s := by
    apply Set.inter_eq_self_of_subset_right
    rintro _ ⟨V,G,sat,_,rfl⟩
    exact ⟨V,G,sat,Set.mem_univ _,rfl⟩
  have bound : #(realizedProcesses Set.univ) ≤ Cardinal.lift.{1} (Order.succ (𝔠 : Cardinal.{0})) := by
    rw [Cardinal.lift_succ,Cardinal.lift_continuum]
    exact realizedProcesses_card_le
  have count := count_below h aleph0_le_continuum bound (by
    intro θ ge fit
    rw [inter,(rank_counts θ ge).1,ite_eq_left fit])
  rwa [inter,Cardinal.lift_succ,Cardinal.lift_continuum] at count

/-- The same count on a fixed infinite vertex type, with the carrier size cap. -/
theorem realizedProcessesOn_Iio_card (V : Type) [Infinite V] {δ : Ordinal.{0}} (h : ω < δ) :
    Cardinal.mk ↥(realizedProcessesOn V ∩ realizedProcesses (Set.Iio δ)) =
      min (Cardinal.lift.{1} δ.card) (Cardinal.lift.{1} (Order.succ (min #V 𝔠))) := by
  apply count_below h (le_min (aleph0_le_mk V) aleph0_le_continuum) (realizedProcessesOn_card_le V)
  intro θ ge fit
  exact (rank_counts_on V θ ge).1.trans (ite_eq_left fit)

/-- Arbitrarily far above a given cut, keep the unused count fixed and
vary the height by ordinal addition on the right. -/
theorem graph_above_cut (V : Type) {δ : Ordinal.{0}} (inf : ω ≤ δ)
    (fit : δ.card ≤ min #V 𝔠) (k : ℕ∞) {β : Ordinal.{0}} (size : β.card ≤ min #V 𝔠) :
    ∃ G : SimpleGraph V, (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
      δ ≤ processRank G ∧ Auxiliary.unusedCount G = k ∧
      Auxiliary.InfiniteSystemAt G (δ + β) ∧ processRank G = ω + 1 + (δ + β) := by
  have room : (δ + β).card ≤ min #V 𝔠 := by
    rw [card_add]
    exact Cardinal.add_le_of_le ((aleph0_le_card.mpr inf).trans fit) fit size
  obtain ⟨G,sat,u,sys,rank,_⟩ := exhausted_graph V (δ + β)
    (aleph0_le_card.mpr (inf.trans le_self_add))
    (room.trans (min_le_right _ _)) (room.trans (min_le_left _ _)) k
  exact ⟨G,sat,le_self_add.trans (le_add_self.trans_eq rank.symm),u,sys,rank⟩

/-- A set containing all infinite-system processes at or above a cut with one prescribed unused
count already has the full lower bound on that carrier. -/
theorem processes_ge_of_high_unused (V : Type) {δ : Ordinal.{0}} (inf : ω ≤ δ)
    (fit : δ.card ≤ min #V 𝔠) (k : ℕ∞) {S : Set Process}
    (incl : ∀ (G : SimpleGraph V) {α : Ordinal.{0}}, (letI := model G; V ⊨ Auxiliary.graphTheory) →
      Auxiliary.InfiniteSystemAt G α → δ ≤ processRank G → Auxiliary.unusedCount G = k → graphProcess G ∈ S) :
    Cardinal.lift.{1} (Order.succ (min #V 𝔠)) ≤ #S := by
  choose G sat high unused sys rank using fun β : Set.Iio (Order.succ (min #V 𝔠)).ord =>
    graph_above_cut V inf fit k (Ordinal.card_le_iff.mpr β.property)
  let f (β) : S := ⟨graphProcess (G β),incl _ (sat β) (sys β) (high β) (unused β)⟩
  have inj : Function.Injective f := by
    intro β γ eq
    have same : processRank (G β) = processRank (G γ) :=
      congrArg Sigma.fst (congrArg Subtype.val eq)
    exact Subtype.ext (add_left_cancel (add_left_cancel
      ((rank β).symm.trans (same.trans (rank γ)))))
  simpa only [cardinalMk_Iio,card_ord] using mk_le_of_injective inj

end VCSimpler.FO.TriangleGraph.Wide
