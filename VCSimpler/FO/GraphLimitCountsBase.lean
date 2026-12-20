module

public import VCSimpler.FO.GraphLimitCountsRank
public import VCSimpler.FO.GraphLimitAgreementBase

/-! # Truncation below a limit and the first limit ω

A process of rank below the cut is determined by its segment.
At ω every graph model has the same segment.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal Cardinal

abbrev SegmentAt (δ : Ordinal.{0}) :=
  ∀ i : Set.Iio δ, ∀ n, Set (GraphTupleType i.val n)

/-- All realized segments of length δ, over arbitrary carriers. -/
def graphSegmentsAt (δ : Ordinal.{0}) : Set (SegmentAt δ) :=
  {p | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    graphSegmentAt G δ = p}

def segmentsAtOn (V : Type) (δ : Ordinal.{0}) : Set (SegmentAt δ) :=
  {p | ∃ G : SimpleGraph V, (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    graphSegmentAt G δ = p}

def lowSegmentsAt (δ : Ordinal.{0}) : Set (SegmentAt δ) :=
  {p | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    processRank G < δ ∧ graphSegmentAt G δ = p}

def highSegmentsAt (δ : Ordinal.{0}) : Set (SegmentAt δ) :=
  {p | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    δ ≤ processRank G ∧ graphSegmentAt G δ = p}

variable {δ : Ordinal.{0}}

/-- Full processes realizing a given segment on any carrier. -/
def extensionsAt (p : SegmentAt δ) : Set Process :=
  {q | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    graphSegmentAt G δ = p ∧ graphProcess G = q}

def extensionsAtOn (V : Type) (p : SegmentAt δ) : Set Process :=
  {q | ∃ G : SimpleGraph V, (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    graphSegmentAt G δ = p ∧ graphProcess G = q}

variable {p : SegmentAt δ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem graphSegmentsAt_eq (δ : Ordinal.{0}) :
    graphSegmentsAt δ = lowSegmentsAt δ ∪ highSegmentsAt δ := by
  ext s
  constructor
  · rintro ⟨U,A,sat,rfl⟩
    rcases lt_or_ge (processRank A) δ with lt | ge
    · exact .inl ⟨U,A,sat,lt,rfl⟩
    · exact .inr ⟨U,A,sat,ge,rfl⟩
  · rintro (⟨U,A,sat,_,rfl⟩ | ⟨U,A,sat,_,rfl⟩) <;> exact ⟨U,A,sat,rfl⟩

theorem segmentsAtOn_subset (V : Type) (δ : Ordinal.{0}) : segmentsAtOn V δ ⊆ graphSegmentsAt δ := by
  rintro _ ⟨A,sat,rfl⟩
  exact ⟨V,A,sat,rfl⟩

theorem extensionsAtOn_subset (V : Type) (p : SegmentAt δ) : extensionsAtOn V p ⊆ extensionsAt p := by
  rintro _ ⟨A,sat,seg,rfl⟩
  exact ⟨V,A,sat,seg,rfl⟩

theorem process_eq_of_segmentAt_low (lim : Order.IsSuccLimit δ)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (low : processRank G < δ) (eq : graphSegmentAt G δ = graphSegmentAt H δ) :
    graphProcess G = graphProcess H :=
  (segmentAt_eq_imp lim (add_omega_le_of_lt_limit lim ((omega_le_processRank G sat).trans_lt low))
    sat eq).resolve_right (fun both => low.not_ge both.1)

/-- Truncation restricts to a bijection on ranks below the cut. The
membership test allows restriction to processes on a particular carrier. -/
private theorem low_card (lim : Order.IsSuccLimit δ) (S : Set (SegmentAt δ)) (P : Set Process)
    (test : ∀ {U : Type} {A : SimpleGraph U}, (letI := model A; U ⊨ Auxiliary.graphTheory) →
      processRank A < δ → (graphProcess A ∈ P ↔ graphSegmentAt A δ ∈ S)) :
    Cardinal.mk ↥(S ∩ lowSegmentsAt δ) =
      Cardinal.mk ↥(P ∩ realizedProcesses (Set.Iio δ)) := by
  let Q := P ∩ realizedProcesses (Set.Iio δ)
  choose U A sat low eq using fun q : Q => q.property.2
  let f (q : Q) : ↥(S ∩ lowSegmentsAt δ) :=
    ⟨_,(test (sat q) (low q)).mp ((eq q).symm ▸ q.property.1),U q,A q,sat q,low q,rfl⟩
  have inj : Function.Injective f := by
    intro q r same
    have e := process_eq_of_segmentAt_low lim (sat q) (low q) (congrArg Subtype.val same)
    exact Subtype.ext ((eq q).symm.trans (e.trans (eq r)))
  have surj : Function.Surjective f := by
    rintro ⟨_,mem,Y,B,t,lt,rfl⟩
    let q : Q := ⟨_,(test t lt).mpr mem,Y,B,t,lt,rfl⟩
    exact ⟨q,Subtype.ext (segmentAt_eq_of_process_eq δ (sat q) (eq q))⟩
  exact (mk_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

theorem lowSegmentsAt_count (lim : Order.IsSuccLimit δ) (gt : ω < δ) :
    #(lowSegmentsAt δ) = min (Cardinal.lift.{1} δ.card) (Order.succ 𝔠) := by
  have e := low_card lim Set.univ Set.univ (by intros; exact iff_of_true trivial trivial)
  rw [Set.univ_inter,Set.univ_inter] at e
  exact e.trans (realizedProcesses_Iio_card gt)

theorem lowSegmentsAtOn_count (V : Type) [Infinite V] (lim : Order.IsSuccLimit δ) (gt : ω < δ) :
    Cardinal.mk ↥(segmentsAtOn V δ ∩ lowSegmentsAt δ) =
      min (Cardinal.lift.{1} δ.card) (Cardinal.lift.{1} (Order.succ (min #V 𝔠))) := by
  refine (low_card lim _ _ ?_).trans (realizedProcessesOn_Iio_card V gt)
  intro U A sat low
  constructor
  · rintro ⟨B,t,e⟩
    exact ⟨B,t,segmentAt_eq_of_process_eq δ t e⟩
  · rintro ⟨B,t,e⟩
    exact ⟨B,t,(process_eq_of_segmentAt_low lim sat low e.symm).symm⟩

theorem extensionsAt_count_of_low (lim : Order.IsSuccLimit δ) (hp : p ∈ lowSegmentsAt δ) :
    #(extensionsAt p) = 1 := by
  obtain ⟨U,A,sat,lt,rfl⟩ := hp
  have e : extensionsAt (graphSegmentAt A δ) = {graphProcess A} := by
    ext q
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨Y,B,t,seg,rfl⟩
      exact (process_eq_of_segmentAt_low lim sat lt seg.symm).symm
    · rintro rfl
      exact ⟨U,A,sat,rfl,rfl⟩
  rw [e,mk_singleton]

theorem extensionsAtOn_count_of_low (lim : Order.IsSuccLimit δ) (hp : p ∈ lowSegmentsAt δ)
    (onV : p ∈ segmentsAtOn V δ) : #(extensionsAtOn V p) = 1 := by
  obtain ⟨A,sat,seg⟩ := onV
  have sub : {graphProcess A} ⊆ extensionsAtOn V p :=
    Set.singleton_subset_iff.mpr ⟨A,sat,seg,rfl⟩
  exact le_antisymm ((mk_le_mk_of_subset (extensionsAtOn_subset V p)).trans_eq
    (extensionsAt_count_of_low lim hp)) ((mk_singleton _).ge.trans (mk_le_mk_of_subset sub))

private theorem omega_model (V : Type) [Infinite V] :
    ∃ A : SimpleGraph V, (letI := model A; V ⊨ Auxiliary.graphTheory) := by
  have fit : (ω : Ordinal.{0}).card ≤ min #V 𝔠 := by
    rw [card_omega0]
    exact le_min (aleph0_le_mk V) aleph0_le_continuum
  obtain ⟨A,sat,_⟩ := graph_above_cut V le_rfl fit 0 (β := ω) fit
  exact ⟨A,sat⟩

theorem graphSegmentsAt_count_omega : #(graphSegmentsAt ω) = 1 := by
  obtain ⟨A,sat⟩ := omega_model ℕ
  have e : graphSegmentsAt ω = {graphSegmentAt A ω} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨ℕ,A,sat,rfl⟩)
    rintro _ ⟨U,B,t,rfl⟩
    exact segmentAt_omega t sat
  rw [e,mk_singleton]

theorem segmentsAtOn_count_omega (V : Type) [Infinite V] : #(segmentsAtOn V ω) = 1 := by
  obtain ⟨A,sat⟩ := omega_model V
  have sub : {graphSegmentAt A ω} ⊆ segmentsAtOn V ω :=
    Set.singleton_subset_iff.mpr ⟨A,sat,rfl⟩
  exact le_antisymm ((mk_le_mk_of_subset (segmentsAtOn_subset V ω)).trans_eq
    graphSegmentsAt_count_omega) ((mk_singleton _).ge.trans (mk_le_mk_of_subset sub))

end VCSimpler.FO.TriangleGraph.Wide
