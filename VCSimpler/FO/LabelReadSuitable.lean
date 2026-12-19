module

public import VCSimpler.FO.LabelReadRestriction
public import VCSimpler.FO.NodeTrace

/-! # The stable ends of generated diagrams

The runs can be chosen once, before the height or the diagram match is
selected. The point set is independent of these choices. Its inclusion
under enlargement follows the old edges along the actual marked path.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Survival

variable {M α β : Type} [lang.Structure M] [DecidableEq M]
  {A : Laws M} {p : ℕ → M} {i j : ℕ} {a : α → M} {u : β → M}
  {F G : Finset (Run p)}

/-- A generated full cut whose entire top block persists. All later
diagrams on this tuple have exactly the indicated transported supports. -/
structure Suitable (A : Laws M) (p : ℕ → M) (i : ℕ) (a : α → M)
    (F : Finset (Run p)) : Prop where
  cuts : ∀ j ≥ i, FullCut p F j (generated p j a)
  stable : ∀ j ≥ i, Nonempty (Stable A (j+1) (p (j+1)) (supportAt F j) (supportAt F (j+1)))
  complete : ∀ j ≥ i, ∀ e ∈ edgesOn A.toLocalLaws (j+1) (supportAt F j),
    ∃ r ∈ F, r.edge j = e
  step : ∀ j ≥ i, Step (j+1) (p (j+1)) (supportAt F j) (supportAt F (j+1))

/-- The same finite family represents every sufficiently late generated end. -/
theorem eventually_suitable [Finite α] [DecidableEq (Point A p)]
    (co : A.order.Cofinal) (hp : MarkedPath p) (a : α → M) :
    ∃ F : Finset (Run p), CutTail co hp (seed a) F ∧
      ∃ k, ∀ i ≥ k, Suitable A p i a F := by
  obtain ⟨F,t,k,hk⟩ := exists_exact_cut_tail co hp (seed_finite a) (fun _ hx => hx.2)
  obtain ⟨l,hl⟩ := t.cuts
  refine ⟨F,t,max k l,fun i hi => ?_⟩
  exact ⟨fun j hj => hk j (by omega),fun j hj => (hl j (by omega)).2.1,
    fun j hj => (hl j (by omega)).2.2.1,fun j hj => (hl j (by omega)).2.2.2⟩

theorem run_mem_edges (A : Laws M) (r : Run p) (i : ℕ) {U : Finset M}
    (sub : r.edge i ⊆ U) : r.edge i ∈ edgesOn A.toLocalLaws (i+1) U := by
  obtain ⟨x,hx,eq⟩ := (r.follows.tail (Nat.zero_le i)).listed A
  exact (mem_edgesOn _).mpr ⟨sub,x,hx.1,eq⟩

theorem run_vertex (A : Laws M) (r : Run p) (i : ℕ) {x : M} (hx : x ∈ r.edge i) :
    Vertex i x := by
  obtain ⟨v,hv,eq⟩ := (r.follows.tail (Nat.zero_le i)).listed A
  rw [← eq] at hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact hv.2.1 j

/-- Once the vertices of a run occur in a generated diagram, each later
diagram also contains its current edge. -/
theorem follow (A : Laws M) (hp : MarkedPath p) {r : Run p}
    (sub : (r.edge i : Set M) ⊆ generated p i a) (le : i ≤ j) :
    (r.edge j : Set M) ⊆ generated p j a := by
  induction j,le using Nat.le_induction with
  | base => exact sub
  | succ j _ ih =>
    exact (r.follows j (Nat.zero_le _)).subset_of_closed
      (generated_closed A p (j+1) a) (Nat.lt_succ_self _) (last_mem _ _ _)
      (ih.trans (generated_mono A hp (Nat.le_succ j) Set.Subset.rfl))

namespace Suitable

variable (s : Suitable A p i a F)
include s

theorem cut : FullCut p F i (generated p i a) := s.cuts i le_rfl

theorem later (le : i ≤ j) : Suitable A p j a F :=
  ⟨fun k hk => s.cuts k (le.trans hk), fun k hk => s.stable k (le.trans hk),
   fun k hk => s.complete k (le.trans hk), fun k hk => s.step k (le.trans hk)⟩

/-- The top vertices coincide with the union of the specified edge family. -/
theorem support_iff (x : M) :
    x ∈ supportAt F i ↔ x ∈ generated p i a ∧ Vertex i x := by
  constructor
  · intro h
    have v := supportAt_vertex A _ _ h
    exact ⟨(s.cut.vertices x v).mpr h,v⟩
  · exact fun h => (s.cut.vertices x h.2).mp h.1

theorem contains {r : Run p} (hr : r ∈ F) : (r.edge i : Set M) ⊆ generated p i a :=
  fun x hx => ((s.support_iff x).mp (mem_biUnion.mpr ⟨r,hr,hx⟩)).1

theorem edge_iff (e : Finset M) :
    e ∈ edgesOn A.toLocalLaws (i+1) (supportAt F i) ↔ ∃ r ∈ F, r.edge i = e := by
  refine ⟨s.complete _ le_rfl e,?_⟩
  rintro ⟨r,hr,rfl⟩
  exact run_mem_edges A r i (subset_biUnion_of_mem (fun r : Run p => r.edge i) hr)

noncomputable def tail (s : Suitable A p i a F) : Tail A p :=
  ⟨supportAt F,i,fun j hj => (s.stable j hj).some⟩

/-- At a suitable level there are no future identifications between
different top edges. The runs need not be members of the chosen family. -/
theorem point_iff {r t : Run p}
    (hr : (r.edge i : Set M) ⊆ generated p i a)
    (ht : (t.edge i : Set M) ⊆ generated p i a) :
    point A r = point A t ↔ r.edge i = t.edge i :=
  s.tail.equal_at (i := i) le_rfl
    (run_mem_edges A r i (fun x hx => (s.support_iff x).mpr ⟨hr hx,run_vertex A r i hx⟩))
    (run_mem_edges A t i (fun x hx => (s.support_iff x).mpr ⟨ht hx,run_vertex A t i hx⟩))

variable [DecidableEq (Point A p)]

theorem point_mem {r : Run p} (hr : (r.edge i : Set M) ⊆ generated p i a) :
    point A r ∈ F.image (point A) := by
  obtain ⟨t,ht,e⟩ := (s.edge_iff _).mp (run_mem_edges A r i
    (fun x hx => (s.support_iff x).mpr ⟨hr hx,run_vertex A r i hx⟩))
  exact mem_image.mpr ⟨t,ht,(s.point_iff (s.contains ht) hr).mpr e⟩

theorem mem_iff (x : Point A p) :
    x ∈ F.image (point A) ↔ ∃ r : Run p, point A r = x ∧
      (r.edge i : Set M) ⊆ generated p i a := by
  constructor
  · intro hx
    obtain ⟨r,hr,e⟩ := mem_image.mp hx
    exact ⟨r,e,s.contains hr⟩
  · rintro ⟨r,rfl,hr⟩
    exact s.point_mem hr

omit [DecidableEq (Point A p)] in
/-- Enlargement preserves actual representatives at the higher level. -/
theorem support_mono (hp : MarkedPath p) (t : Suitable A p j u G)
    (le : i ≤ j) (sub : Set.range a ⊆ Set.range u) :
    supportAt F j ⊆ supportAt G j := by
  intro x hx
  obtain ⟨r,hr,hx⟩ := mem_biUnion.mp hx
  exact (t.support_iff x).mpr
    ⟨generated_mono A hp le_rfl sub ((s.later le).contains hr hx),run_vertex A r j hx⟩

/-- The old survivor block is a subset of the enlarged one. -/
theorem points_mono (hp : MarkedPath p) (t : Suitable A p j u G)
    (sub : Set.range a ⊆ Set.range u) : F.image (point A) ⊆ G.image (point A) := by
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  exact (t.later (le_max_right i j)).point_mem
    (((s.later (le_max_left i j)).contains hr).trans (generated_mono A hp le_rfl sub))

theorem points_eq (hp : MarkedPath p) (t : Suitable A p j a G) :
    F.image (point A) = G.image (point A) :=
  Finset.Subset.antisymm (s.points_mono hp t Set.Subset.rfl)
    (t.points_mono hp s Set.Subset.rfl)

theorem block [Finite α] (co : A.order.Cofinal) (hp : MarkedPath p) :
    (system co hp).data.part (F.image (point A)) := by
  obtain ⟨G,t,k,hk⟩ := eventually_suitable co hp a
  rw [s.points_eq hp (hk k le_rfl)]
  exact t.block

end Suitable

end VCSimpler.FO.Auxiliary.LabelRead
