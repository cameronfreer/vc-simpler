module

public import VCSimpler.FO.TriangleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Diameter of the triangle graph

A single requested incidence puts any tip within two steps of any owner.
The path bounds need no cardinality assumption. Infinitely many owners
in particular supply a pair witnessing that the upper bound is sharp. -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {o p x y : V}
variable (L : Laws G) (E : SparseExtension G)

include E in
theorem owner_tip_edist_le_two (ho : Owner G o) (hx : Tip G x) :
    G.edist o x ≤ 2 := by
  by_cases e : G.Adj o x
  · rw [edist_eq_one_iff_adj.mpr e]
    decide
  obtain ⟨a, _, t, _, _, edges⟩ :=
    E o ho {x} {x} (Set.finite_singleton x) (by simpa using hx) (Set.Subset.rfl)
      (by rintro u (rfl : u = x) v (rfl : v = u); exact G.irrefl)
      (by simpa using e)
  have ax := (edges x rfl).1.mpr rfl
  simpa using (Walk.cons t.1 (.cons ax .nil)).edist_le

include L

theorem owners_edist_gt_two (ho : Owner G o) (hp : Owner G p) (ne : o ≠ p) :
    2 < G.edist o p := by
  refine two_lt_edist_iff.mpr ⟨ne, owners_nonadjacent L ho hp, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  obtain ⟨e, f⟩ := G.mem_commonNeighbors.mp hx
  exact ne (owner_unique L hp ho f e)

theorem owner_walk_gt_two (ho : Owner G o) (hp : Owner G p) (ne : o ≠ p)
    (w : G.Walk o p) : 2 < w.length := by
  exact_mod_cast (owners_edist_gt_two L ho hp ne).trans_le w.edist_le

include E

private theorem owner_edist_le_three (ho : Owner G o) (y : V) : G.edist o y ≤ 3 := by
  by_cases hy : Owner G y
  · obtain ⟨a, _, t⟩ := L.cover y
    refine (G.edist_triangle (v := a)).trans ?_
    rw [edist_eq_one_iff_adj.mpr t.1.symm]
    exact (add_le_add_left (owner_tip_edist_le_two E ho (owner_neighbor L hy t.1)) 1).trans
      (by decide)
  · exact (owner_tip_edist_le_two E ho ((tip_iff L y).mpr hy)).trans (by decide)

theorem edist_le_three (x y : V) : G.edist x y ≤ 3 := by
  by_cases hx : Owner G x
  · exact owner_edist_le_three L E hx y
  by_cases hy : Owner G y
  · rw [edist_comm]
    exact owner_edist_le_three L E hy x
  obtain ⟨o, _, ho, t⟩ := (tip_iff L x).mpr hx
  refine (G.edist_triangle (v := o)).trans ?_
  rw [edist_eq_one_iff_adj.mpr t.1.symm]
  exact (add_le_add_right (owner_tip_edist_le_two E ho ((tip_iff L y).mpr hy)) 1).trans
    (by decide)

theorem exists_path_le_three (x y : V) :
    ∃ w : G.Walk x y, w.IsPath ∧ w.length ≤ 3 := by
  have h := edist_le_three L E x y
  have r := reachable_of_edist_ne_top (lt_of_le_of_lt h (by decide)).ne
  obtain ⟨w, path, len⟩ := r.exists_path_of_dist
  refine ⟨w, path, len.le.trans ?_⟩
  exact_mod_cast natCast_dist_le_edist.trans h

theorem owners_edist_eq_three (ho : Owner G o) (hp : Owner G p) (ne : o ≠ p) :
    G.edist o p = 3 := by
  refine le_antisymm (edist_le_three L E o p) ?_
  exact (show (3 : ℕ∞) ≤ 2 + 1 by decide).trans
    (Order.add_one_le_of_lt (owners_edist_gt_two L ho hp ne))

theorem diameter_three (inf : {o | Owner G o}.Infinite) :
    (∀ x y, ∃ w : G.Walk x y, w.IsPath ∧ w.length ≤ 3) ∧
    (∃ o p, Owner G o ∧ Owner G p ∧ o ≠ p ∧ G.edist o p = 3) := by
  obtain ⟨o, ho, p, hp, ne⟩ := inf.nontrivial
  exact ⟨exists_path_le_three L E, o, p, ho, hp, ne, owners_edist_eq_three L E ho hp ne⟩

end VCSimpler.FO.TriangleGraph
