module

public import VCSimpler.FO.GraphSegments
public import VCSimpler.FO.FaceStageSpectrum

/-! # Graph segments at uncountable process rank

The unused-center count classifies these segments. Exhaustion at ω₁
realizes every value on each uncountable vertex type.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal Cardinal
open scoped ENat

/-- Sequences of levels in every arity at depths strictly below ω₁. -/
abbrev Segment := ∀ i : Set.Iio (ω₁ : Ordinal.{0}), ∀ n, Set (GraphTupleType i.val n)

/-- Segments realized at uncountable process rank on a given vertex type. -/
def highSegmentsOn (V : Type) : Set Segment :=
  {p | ∃ G : SimpleGraph V, (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    ω₁ ≤ processRank G ∧ graphSegment G = p}

/-- Segments realized at uncountable process rank on any vertex type. -/
def highSegments : Set Segment :=
  {p | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    ω₁ ≤ processRank G ∧ graphSegment G = p}

theorem highSegment_eq_iff {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (g : ω₁ ≤ processRank G) (h : ω₁ ≤ processRank H) :
    graphSegment G = graphSegment H ↔ Auxiliary.unusedCount G = Auxiliary.unusedCount H :=
  (graphSegment_eq_iff G H).trans (high_agreement_iff sat sat' g h)

private theorem high_witness (V : Type) [Uncountable V] (k : ℕ∞) :
    ∃ G : SimpleGraph V, (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
      ω₁ ≤ processRank G ∧ Auxiliary.unusedCount G = k := by
  obtain ⟨G,sat,u,_,r,_⟩ := exhausted_graph V ω₁
    (by rw [card_omega]; exact aleph0_lt_aleph_one.le)
    (by rw [card_omega]; exact aleph_one_le_continuum)
    (by rw [card_omega]; exact aleph_one_le_iff.mpr aleph0_lt_mk) k
  exact ⟨G,sat,le_add_self.trans_eq r.symm,u⟩

/-- Every high segment occurs on every uncountable carrier. -/
theorem highSegmentsOn_eq (V : Type) [Uncountable V] : highSegmentsOn V = highSegments := by
  refine Set.Subset.antisymm (fun _ ⟨G,sat,g,eq⟩ => ⟨V,G,sat,g,eq⟩) ?_
  rintro _ ⟨W,H,sat',h,rfl⟩
  obtain ⟨G,sat,g,u⟩ := high_witness V (Auxiliary.unusedCount H)
  exact ⟨G,sat,g,(highSegment_eq_iff sat sat' g h).mpr u⟩

/-- On an uncountable carrier the unused counts give exactly countably many segments. -/
theorem highSegmentsOn_count (V : Type) [Uncountable V] : #(highSegmentsOn V) = ℵ₀ := by
  choose G sat high unused using high_witness V
  have cnt : (highSegmentsOn V).Countable := by
    apply (Set.countable_range (fun k => graphSegment (G k))).mono
    rintro _ ⟨H,sat',h,rfl⟩
    exact ⟨Auxiliary.unusedCount H,(highSegment_eq_iff (sat _) sat' (high _) h).mpr (unused _)⟩
  let f (n : ℕ) : highSegmentsOn V := ⟨graphSegment (G n),G n,sat n,high n,rfl⟩
  have : Infinite (highSegmentsOn V) := by
    apply Infinite.of_injective f
    intro m n eq
    have same := (highSegment_eq_iff (sat m) (sat n) (high m) (high n)).mp
      (congrArg Subtype.val eq)
    exact ENat.natCast_inj.mp ((unused m).symm.trans (same.trans (unused n)))
  let _ := cnt.to_subtype
  exact mk_eq_aleph0 _

/-- There are exactly countably many high segments across all carriers. -/
theorem highSegments_count : #highSegments = ℵ₀ := by
  let V := (ω₁ : Ordinal.{0}).ToType
  have size : #V = ℵ₁ := by simp [V]
  have : Uncountable V := aleph0_lt_mk_iff.mp (aleph0_lt_aleph_one.trans_eq size.symm)
  rw [← highSegmentsOn_eq V]
  exact highSegmentsOn_count V

end VCSimpler.FO.TriangleGraph.Wide
