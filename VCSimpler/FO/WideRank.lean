module

public import VCSimpler.FO.WideDeparture
public import VCSimpler.FO.SurvivorRank
public import VCSimpler.FO.OrbitLow

/-! # Rank witnesses in a graph of arbitrary cardinality

The comparison of representatives uses all-depth agreement, with no
appeal to the existence of automorphisms or countable submodels.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Ordinal TauCeti Auxiliary Auxiliary.LabelRead Auxiliary.LevelOneOrbit
open Auxiliary.Survival Unsigned.System.LinearLabels
open TriangleGraph.CutLift (Center)
open scoped Classical ENat TriangleGraph

attribute [local instance] decoded centerDec

variable {V : Type} {G : SimpleGraph V}
  (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
  {A : Auxiliary.Laws (Center G)} {p : ℕ → Center G} {hp : MarkedPath p}
  {c : A.order.Cofinal} {α β : Ordinal.{0}}
  (height : (system (l := A) c hp).IsHeight α)

include sat height

theorem bf_of_surviving_to (le : β ≤ α) {x y : Center G} {r t : Run p}
    (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (a : point A r ∈ (system (l := A) c hp).remaining β)
    (b : point A t ∈ (system (l := A) c hp).remaining β) :
    letI := HubFormulas.model G
    BFEquiv (L := HubFormulas.lang) (ω + 1 + β) 1 ![x.val] ![y.val] := by
  let := HubFormulas.model G
  apply depth_singleton_iff.mp
  apply graph_bf_of_decode_bf sat sat
  apply bf_of_record A c hp height le hx hy
  exact ((Copy.encode_none ..).mpr ((system (l := A) c hp).remaining_iff_present.mp a)).trans
    ((Copy.encode_none ..).mpr ((system (l := A) c hp).remaining_iff_present.mp b)).symm

variable [Infinite (Point A p)]

/-- One vertex works in every round in which its point is still present. -/
theorem graph_present_gt (lt : β < α) {x : Center G} {r : Run p}
    (hx : r.edge 0 = {x}) (a : point A r ∈ (system (l := A) c hp).remaining β) :
    letI := HubFormulas.model G
    ω + 1 + β < orbitRank (L := HubFormulas.lang) ![x.val] := by
  let := HubFormulas.model G
  obtain ⟨y,z,t,u,hy,hz,ht,hu,_⟩ := exists_departure_pair A c hp height lt
  have atY := bf_of_surviving_to sat height lt.le hx hy a (by
    rw [Unsigned.System.remaining_iff_present,ht]; exact le_rfl)
  have atZ := bf_of_surviving_to sat height lt.le hx hz a (by
    rw [Unsigned.System.remaining_iff_present,hu]; exact le_rfl)
  by_contra! le
  have stable := (mem_orbitStable_iff ..).mp ((orbitRank_le_iff ..).mp le)
  exact not_bf_of_time_ne height lt hy hz ht hu (by decide)
    (((stable _ atY _).symm).trans (stable _ atZ _))

theorem graph_permanent_gt (pos : α ≠ 0) (high : 0 < (system (l := A) c hp).K
    ((system (l := A) c hp).remaining α)) :
    ω + 1 + α < graphInternalRank G := by
  let := HubFormulas.model G
  obtain ⟨x,r,hx,hr⟩ := exists_permanent_run A c hp height high
  refine lt_of_le_of_lt ?_ (orbitRank_lt_internalScottRank (L := HubFormulas.lang) ![x.val])
  apply (Ordinal.add_le_iff pos).mpr
  intro β lt
  apply graph_present_gt sat height lt hx
  rw [Unsigned.System.remaining_iff_present,hr]
  trivial

theorem graph_low_gt (low : let S := system (l := A) c hp
    ∃ z ∈ S.remaining α, S.b (S.remaining α) z < S.K (S.remaining α)) :
    ω + 1 + α < processRank G := by
  let := HubFormulas.model G
  obtain ⟨x,y,r,t,hx,hy,lr,lt,left,right,_⟩ := exists_low_pair_entries A c hp height low
  have h := bf_of_surviving_to sat height le_rfl hx hy
    ((height.permanent_iff _).mp lr) ((height.permanent_iff _).mp lt)
  by_contra! le
  have small := (orbitRank_le_selfStabilizationOrdinal (L := HubFormulas.lang) ![x.val]).trans le
  exact not_bf_of_b_ne height le_rfl hx hy (left.trans_eq right.symm).ne
    ((mem_orbitStable_iff ..).mp ((orbitRank_le_iff ..).mp small) _ h _)

omit height [Infinite (Point A p)] in
/-- In particular an uncountable height forces both ranks to be uncountable. -/
theorem rank_lower_of_positive_height (h : InfiniteSystemAt G α) (pos : α ≠ 0) :
    ω + 1 + α ≤ processRank G := by
  let := HubFormulas.model G
  obtain ⟨L,co,q,hq,inf,stop⟩ := h
  let _ : Infinite (Point (M := Center G) L q) := inf
  apply (Ordinal.add_le_iff pos).mpr
  intro β lt
  obtain ⟨x,r,hx,hr⟩ := exists_departure_run L co hq stop lt 1
  refine (graph_present_gt sat stop lt hx ?_).trans_le (orbitRank_le_selfStabilizationOrdinal _)
  erw [Unsigned.System.remaining_iff_present,hr]
  exact le_rfl

end VCSimpler.FO.TriangleGraph.Wide
