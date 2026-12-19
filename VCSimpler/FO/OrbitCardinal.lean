module

public import VCSimpler.FO.GraphInternalRank

/-! # Counting tuple classes at depth ω₁ -/

public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal Cardinal TauCeti

/-- Each representative stabilizes at a countable orbit rank. Among classes
with the same such rank, the type at that depth distinguishes the classes. -/
theorem tuple_card_le_aleph_one {V : Type} (G : SimpleGraph V)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory) (low : graphInternalRank G ≤ ω₁) (n : ℕ) :
    letI := model G
    #(Quotient (bfTupleSetoid lang (fun _ : Unit => V) (ω₁ : Ordinal.{0}) n)) ≤ ℵ₁ := by
  let := model G
  let S (β : Ordinal.{0}) := bfTupleSetoid lang (fun _ : Unit => V) β n
  let rank (q : Quotient (S ω₁)) := orbitRank (L := lang) q.out.2
  refine mk_le_aleph_one_of_countable_preimage (r := rank)
    (fun q => (orbitRank_lt_internalScottRank (L := lang) q.out.2).trans_le low) ?_
  intro β small
  have : Countable (Quotient (S β)) := countable_bfTupleSetoid G sat β small n
  let code (q : Quotient (S ω₁)) := Quotient.mk (S β) q.out
  refine Set.MapsTo.countable_of_injOn (f := code) (fun _ _ => Set.mem_univ _) ?_ Set.countable_univ
  intro q hq p _ eq
  have same : BFEquiv (L := lang) β n q.out.2 p.out.2 :=
    bfTupleSetoid_apply.mp (Quotient.exact eq)
  have stable : β ∈ orbitStable (L := lang) q.out.2 := by
    rw [← show rank q = β from hq]
    exact orbitRank_mem_orbitStable _
  rw [← Quotient.out_eq q, ← Quotient.out_eq p]
  exact Quotient.sound (bfTupleSetoid_apply.mpr ((mem_orbitStable_iff ..).mp stable _ same ω₁))

end VCSimpler.FO.TriangleGraph.Wide
