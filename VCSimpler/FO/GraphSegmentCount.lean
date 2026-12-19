module

public import VCSimpler.FO.GraphHighSegments
public import VCSimpler.FO.FaceCarrier

/-! # Counting the realized graph levels strictly below ω₁ -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal Cardinal

/-- Initial segments from models whose full process has countable rank. -/
def lowSegments : Set Segment :=
  {p | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    processRank G < ω₁ ∧ graphSegment G = p}

def segmentsOn (V : Type) : Set Segment :=
  {p | ∃ G : SimpleGraph V, (letI := model G; V ⊨ Auxiliary.graphTheory) ∧ graphSegment G = p}

def graphSegments : Set Segment :=
  {p | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    graphSegment G = p}

/-- Truncation loses no information at countable process rank. -/
theorem lowSegments_count : #lowSegments = ℵ₁ := by
  let P := realizedProcesses (Set.Iio ω₁)
  choose V G sat low eq using fun p : P => p.property
  let f (p : P) : lowSegments := ⟨_,V p,G p,sat p,low p,rfl⟩
  have inj : Function.Injective f := by
    intro p q h
    have same := (segment_eq_iff (sat p) (sat q)).mp (congrArg Subtype.val h)
    have lt : processRank (G p) < ω₁ := low p
    exact Subtype.ext ((eq p).symm.trans
      ((same.resolve_right (fun a => lt.not_ge a.1)).trans (eq q)))
  have surj : Function.Surjective f := by
    rintro ⟨_,W,H,t,sm,rfl⟩
    let p : P := ⟨_,W,H,t,sm,rfl⟩
    exact ⟨p,Subtype.ext ((segment_eq_iff (sat p) t).mpr (.inl (eq p)))⟩
  exact (mk_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm.trans countable_rank_processes_card

/-- All the low segments persist on every infinite carrier. -/
theorem lowSegments_subset (V : Type) [Infinite V] : lowSegments ⊆ segmentsOn V := by
  rintro _ ⟨W,H,sat,small,rfl⟩
  obtain ⟨G,t,eq⟩ := countable_rank_subset V ⟨W,H,sat,small,rfl⟩
  exact ⟨G,t,(segment_eq_iff t sat).mpr (.inl eq)⟩

/-- Only countably many further segments can come from uncountable ranks. -/
theorem graphSegments_count : #graphSegments = ℵ₁ := by
  have all : graphSegments = lowSegments ∪ highSegments := by
    ext p
    constructor
    · rintro ⟨V,G,sat,rfl⟩
      rcases lt_or_ge (processRank G) ω₁ with lt | ge
      · exact .inl ⟨V,G,sat,lt,rfl⟩
      · exact .inr ⟨V,G,sat,ge,rfl⟩
    · rintro (⟨V,G,sat,_,rfl⟩ | ⟨V,G,sat,_,rfl⟩) <;> exact ⟨V,G,sat,rfl⟩
  rw [all]
  refine le_antisymm ((mk_union_le _ _).trans ?_)
    (lowSegments_count.ge.trans (mk_le_mk_of_subset Set.subset_union_left))
  rw [lowSegments_count,highSegments_count]
  exact (Cardinal.add_eq_left aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le).le

theorem segmentsOn_count (V : Type) [Infinite V] : #(segmentsOn V) = ℵ₁ := by
  have sub : segmentsOn V ⊆ graphSegments := by
    rintro _ ⟨G,t,rfl⟩
    exact ⟨V,G,t,rfl⟩
  exact le_antisymm ((mk_le_mk_of_subset sub).trans graphSegments_count.le)
    (lowSegments_count.ge.trans (mk_le_mk_of_subset (lowSegments_subset V)))

end VCSimpler.FO.TriangleGraph.Wide
