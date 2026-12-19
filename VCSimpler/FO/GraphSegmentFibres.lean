module

public import VCSimpler.FO.GraphSegmentCount
public import VCSimpler.FO.FaceStageCountExact

/-! # Full graph processes extending a countable-depth segment

A low segment determines one process. For a high segment we fix the
unused count and vary the deletion height, obtaining as many extensions
as there are processes on the carrier.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal Cardinal

/-- Full processes extending `p` on the specified vertex type. -/
def extensionsOn (V : Type) (p : Segment) : Set Process :=
  {q | ∃ G : SimpleGraph V, (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    graphSegment G = p ∧ graphProcess G = q}

/-- Full processes extending `p` on any vertex type. -/
def extensions (p : Segment) : Set Process :=
  {q | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    graphSegment G = p ∧ graphProcess G = q}

variable {p : Segment}

theorem extensionsOn_subset (V : Type) (p : Segment) : extensionsOn V p ⊆ extensions p := by
  rintro _ ⟨G,sat,seg,rfl⟩
  exact ⟨V,G,sat,seg,rfl⟩

/-- Each high segment has the full number of extensions on every
uncountable carrier, even when the carrier is larger than the continuum. -/
theorem extensionsOn_count_of_high (V : Type) [Uncountable V] (hp : p ∈ highSegments) :
    #(extensionsOn V p) = Cardinal.lift.{1} (Order.succ (min #V 𝔠)) := by
  have sub : extensionsOn V p ⊆ realizedProcessesOn V := by
    rintro _ ⟨G,sat,_,rfl⟩
    exact ⟨G,sat,rfl⟩
  have big : ℵ₁ ≤ min #V 𝔠 :=
    le_min (aleph_one_le_iff.mpr aleph0_lt_mk) aleph_one_le_continuum
  have inf := aleph0_lt_aleph_one.le.trans big
  refine le_antisymm ((mk_le_mk_of_subset sub).trans_eq (realizedProcessesOn_card_eq V))
    (processes_card_ge_of_heights inf ?_)
  obtain ⟨W,H,sat',high,rfl⟩ := hp
  intro α size
  have large : ω₁ ≤ α := by
    rw [← ord_aleph,ord_le,size]
    exact big
  obtain ⟨G,sat,unused,sys,rank,_⟩ := exhausted_graph V α (inf.trans_eq size.symm)
    (size.le.trans (min_le_right _ _)) (size.le.trans (min_le_left _ _))
    (Auxiliary.unusedCount H)
  have g : ω₁ ≤ processRank G := large.trans (le_add_self.trans_eq rank.symm)
  exact ⟨graphProcess G,⟨G,sat,(highSegment_eq_iff sat sat' g high).mpr unused,rfl⟩,
    V,G,sat,sys,rfl⟩

/-- A carrier of size continuum already supplies the global lower bound. -/
theorem extensions_count_of_high (hp : p ∈ highSegments) :
    #(extensions p) = Order.succ 𝔠 := by
  have sub : extensions p ⊆ realizedProcesses Set.univ := by
    rintro _ ⟨V,G,sat,_,rfl⟩
    exact ⟨V,G,sat,Set.mem_univ _,rfl⟩
  let V := (𝔠 : Cardinal.{0}).ord.ToType
  have size : #V = 𝔠 := mk_ord_toType _
  let _ : Uncountable V := aleph0_lt_mk_iff.mp (aleph0_lt_continuum.trans_eq size.symm)
  have count := extensionsOn_count_of_high V hp
  rw [size,min_self,Cardinal.lift_succ,Cardinal.lift_continuum] at count
  exact le_antisymm ((mk_le_mk_of_subset sub).trans_eq realizedProcesses_univ_card_eq)
    (count.ge.trans (mk_le_mk_of_subset (extensionsOn_subset V p)))

/-- A countable-rank representative determines the entire process. -/
theorem extensions_count_of_low (hp : p ∈ lowSegments) : #(extensions p) = 1 := by
  obtain ⟨V,G,sat,low,rfl⟩ := hp
  have eq : extensions (graphSegment G) = {graphProcess G} := by
    ext q
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨W,H,t,seg,rfl⟩
      exact ((segment_eq_iff t sat).mp seg).resolve_right (fun h => low.not_ge h.2.1)
    · rintro rfl
      exact ⟨V,G,sat,rfl,rfl⟩
  rw [eq,mk_singleton]

/-- The unique extension of a low segment occurs on every infinite carrier. -/
theorem extensionsOn_count_of_low (V : Type) [Infinite V] (hp : p ∈ lowSegments) :
    #(extensionsOn V p) = 1 := by
  obtain ⟨G,sat,seg⟩ := lowSegments_subset V hp
  have sub : {graphProcess G} ⊆ extensionsOn V p :=
    Set.singleton_subset_iff.mpr ⟨G,sat,seg,rfl⟩
  exact le_antisymm ((mk_le_mk_of_subset (extensionsOn_subset V p)).trans_eq
    (extensions_count_of_low hp)) ((mk_singleton _).ge.trans (mk_le_mk_of_subset sub))

end VCSimpler.FO.TriangleGraph.Wide
