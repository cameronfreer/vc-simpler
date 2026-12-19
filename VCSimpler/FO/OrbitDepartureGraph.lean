module

public import VCSimpler.FO.OrbitDeparture
public import VCSimpler.FO.AuxiliaryLevelOneLifeGraph
public import VCSimpler.FO.TriangleThinness

/-! # Survivor labels on graph vertices

A level-one representative is a center whose singleton starts a surviving
run. Its label is intrinsic to the vertex. In particular, `none` asserts
that this run represents a permanent point.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Ordinal TauCeti Survival
open TriangleGraph (Owner Presents reports)
open scoped Classical TriangleGraph

variable {V : Type} {G : SimpleGraph V} {α β : Ordinal.{0}}

namespace LevelOneOrbit

variable {M : Type} [lang.Structure M] {u : M → V} {x y : M}

/-- A graph automorphism carrying one center to another gives the same
action on those points of the auxiliary model. -/
theorem aux_aut_of_graph_aut (A : Laws M) (pres : Presents G u (reports lang M))
    (F : G ≃g G) (hit : F (u x) = u y) : ∃ e : M ≃[lang] M, e x = y := by
  let := HubFormulas.model G
  have : Infinite M := infinite M ((model_iff M).mpr A)
  let f : V ≃[HubFormulas.lang] V := {
    toEquiv := F.toEquiv
    map_fun' := fun {_} a => nomatch a
    map_rel' := by intro n R v; cases R; exact F.map_rel_iff }
  obtain ⟨e, he⟩ := descends_aut pres f
  exact ⟨e, pres.inj ((he x).symm.trans hit)⟩

variable [DecidableEq M] (A : Laws M) (c : A.order.Cofinal)
  {p : ℕ → M} [DecidableEq (Point A p)] (hp : MarkedPath p)
  (pres : Presents G u (reports lang M)) {r t : Run p}

include pres

theorem not_graph_aut_of_label_ne (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (ne : (system (l := A) c hp).label (point A r) ≠ (system (l := A) c hp).label (point A t)) :
    ¬ ∃ F : G ≃g G, F (u x) = u y := by
  rintro ⟨F, hit⟩
  exact not_aut_of_label_ne A c hp hx hy ne (aux_aut_of_graph_aut A pres F hit)

/-- This also distinguishes two permanent points with unequal terminal entries. -/
theorem not_graph_aut_of_b_ne (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y}) {ξ : Ordinal.{0}}
    (ne : let s := system (l := A) c hp
          s.b (s.remaining ξ) (point A r) ≠ s.b (s.remaining ξ) (point A t)) :
    ¬ ∃ F : G ≃g G, F (u x) = u y := by
  rintro ⟨F, hit⟩
  obtain ⟨e, he⟩ := aux_aut_of_graph_aut A pres F hit
  exact ne (b_eq_of_aut A c hp hx hy e he ξ)

omit pres in
/-- At any depth at least the first vertex's orbit rank, agreement would
give an automorphism of the countable graph. -/
theorem not_graph_bf_of_not_aut [Countable V] {v w : V}
    (noAut : ¬ ∃ F : G ≃g G, F v = w) :
    letI := HubFormulas.model G
    ∀ δ : Ordinal.{0}, orbitRank (L := HubFormulas.lang) ![v] ≤ δ →
      ¬ BFEquiv (L := HubFormulas.lang) δ 1 ![v] ![w] := by
  let := HubFormulas.model G
  intro δ le agree
  obtain ⟨e, hit⟩ := (bfEquiv_orbitRank_iff_exists_equiv_comp_eq _ _).mp (agree.mono le)
  exact noAut ⟨{ toEquiv := e.toEquiv
                 map_rel_iff' := fun {a b} => e.map_rel HubFormulas.adj ![a,b] }, congrFun hit 0⟩

omit pres in
theorem not_graph_bf_all_of_not_aut [Countable V] {v w : V}
    (noAut : ¬ ∃ F : G ≃g G, F v = w) :
    letI := HubFormulas.model G
    ¬ ∀ δ : Ordinal.{0}, BFEquiv (L := HubFormulas.lang) δ 1 ![v] ![w] :=
  fun all => not_graph_bf_of_not_aut noAut _ le_rfl (all _)

theorem not_graph_bf_all_of_label_ne [Countable V] (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (ne : (system (l := A) c hp).label (point A r) ≠ (system (l := A) c hp).label (point A t)) :
    letI := HubFormulas.model G
    ¬ ∀ δ : Ordinal.{0}, BFEquiv (L := HubFormulas.lang) δ 1 ![u x] ![u y] :=
  not_graph_bf_all_of_not_aut (not_graph_aut_of_label_ne A c hp pres hx hy ne)

end LevelOneOrbit

/-- A vertex represents a survivor with the indicated canonical label.
The marked path and the representative are internal to this predicate. -/
def HasSurvivorLabel (G : SimpleGraph V) (v : V) (z : Stamp) : Prop :=
  letI := TriangleGraph.T2.decode lang G
  letI : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
  ∃ (A : Laws {x // Owner G x}) (c : A.order.Cofinal)
    (p : ℕ → {x // Owner G x}) (hp : MarkedPath p)
    (x : {x // Owner G x}) (r : Run p),
    x.val = v ∧ r.edge 0 = {x} ∧ (system (l := A) c hp).label (point A r) = z

namespace HasSurvivorLabel

open LevelOneOrbit

variable {v w : V} {z z' : Stamp}

/-- Recover a witness using any specified cofinal marked path. -/
theorem iff_run (G : SimpleGraph V) :
    letI := TriangleGraph.T2.decode lang G
    letI : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
    ∀ (A : Laws {x // Owner G x}) (c : A.order.Cofinal) {p : ℕ → {x // Owner G x}}
      (hp : MarkedPath p), HasSurvivorLabel G v z ↔
      ∃ (x : {x // Owner G x}) (r : Run p), x.val = v ∧ r.edge 0 = {x} ∧
        (system (l := A) c hp).label (point A r) = z := by
  let := TriangleGraph.T2.decode lang G
  let : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
  intro A c p hp
  constructor
  · rintro ⟨B, d, q, hq, a, r, h⟩
    obtain rfl := hp.unique hq A.order A.nodes A.marks c
    exact ⟨a, r, h⟩
  · rintro ⟨a, r, h⟩
    exact ⟨A, c, p, hp, a, r, h⟩

theorem unique (a : HasSurvivorLabel G v z) (b : HasSurvivorLabel G v z') : z = z' := by
  let := TriangleGraph.T2.decode lang G
  let : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
  obtain ⟨A, c, p, hp, x, r, rfl, hx, rfl⟩ := a
  obtain ⟨y, t, eq, hy, rfl⟩ := (iff_run G A c hp).mp b
  obtain rfl : y = x := Subtype.ext eq
  rw [Run.ext A (hx.trans hy.symm)]

/-- Such vertices realize the graph formula for level-one edges. -/
theorem graphEdge (a : HasSurvivorLabel G v z) :
    letI := HubFormulas.model G
    Rado.graphEdge.Realize (fun _ => v) := by
  let := HubFormulas.model G
  let := TriangleGraph.T2.decode lang G
  let : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
  obtain ⟨A, _, _, _, x, r, eq, hx, _⟩ := a
  exact (Rado.realize_graphEdge G _).mpr ⟨x, eq, run_edge A r hx⟩

theorem not_aut (a : HasSurvivorLabel G v z) (b : HasSurvivorLabel G w z')
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) (ne : z ≠ z') :
    ¬ ∃ F : G ≃g G, F v = w := by
  let := TriangleGraph.T2.decode lang G
  let : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
  obtain ⟨A, c, p, hp, x, r, rfl, hx, hr⟩ := a
  obtain ⟨y, t, rfl, hy, ht⟩ := (iff_run G A c hp).mp b
  exact not_graph_aut_of_label_ne A c hp (TriangleGraph.decode_model theory G sat).2 hx hy
    (by rwa [hr, ht])

theorem not_bf_all [Countable V] (a : HasSurvivorLabel G v z) (b : HasSurvivorLabel G w z')
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) (ne : z ≠ z') :
    letI := HubFormulas.model G
    ¬ ∀ δ : Ordinal.{0}, BFEquiv (L := HubFormulas.lang) δ 1 ![v] ![w] :=
  not_graph_bf_all_of_not_aut (a.not_aut b sat ne)

/-- One countable depth separates this vertex from all differently labelled ones. -/
theorem exists_separating_depth [Countable V] (a : HasSurvivorLabel G v z)
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) :
    letI := HubFormulas.model G
    ∃ δ : Ordinal.{0}, δ < ω₁ ∧ ∀ w z', HasSurvivorLabel G w z' → z ≠ z' →
      ¬ BFEquiv (L := HubFormulas.lang) δ 1 ![v] ![w] := by
  let := HubFormulas.model G
  refine ⟨orbitRank (L := HubFormulas.lang) ![v],
    (orbitRank_lt_internalScottRank _).trans internalScottRank_lt_omega_one, ?_⟩
  exact fun _ _ b ne => not_graph_bf_of_not_aut (a.not_aut b sat ne) _ le_rfl

end HasSurvivorLabel

/-- Exactly the rounds before the stop occur, each with every positive time. -/
theorem InfiniteSystemAt.departure_iff (h : InfiniteSystemAt G α) (d : ℕ+) :
    (∃ v, HasSurvivorLabel G v (some (β, d))) ↔ β < α := by
  let := TriangleGraph.T2.decode lang G
  let : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
  obtain ⟨A, c, p, hp, inf, height⟩ := h
  let s := system (l := A) c hp
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨_, _, _, _, hlabel⟩ := (HasSurvivorLabel.iff_run G A c hp).mp hv
    exact height.label_lt hlabel
  · intro lt
    obtain ⟨x, r, hx, hr⟩ := LevelOneOrbit.exists_departure_run A c hp height lt d
    exact ⟨x.val, A, c, p, hp, x, r, rfl, hx, hr⟩

/-- The two labels are witnessed inside a single graph. Both vertices are
level-one centers and no automorphism or all-depth agreement identifies them. -/
theorem InfiniteSystemAt.exists_departure_pair [Countable V] (h : InfiniteSystemAt G α)
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) (lt : β < α) :
    letI := HubFormulas.model G
    ∃ x y, HasSurvivorLabel G x (some (β, 1)) ∧ HasSurvivorLabel G y (some (β, 2)) ∧
      (¬ ∃ F : G ≃g G, F x = y) ∧
      ¬ ∀ δ : Ordinal.{0}, BFEquiv (L := HubFormulas.lang) δ 1 ![x] ![y] := by
  obtain ⟨x, hx⟩ := (h.departure_iff 1).mpr lt
  obtain ⟨y, hy⟩ := (h.departure_iff 2).mpr lt
  have ne : (some (β, 1) : Stamp) ≠ some (β, 2) :=
    fun eq => (by decide : (1 : ℕ+) ≠ 2) (Prod.mk.inj (Option.some.inj eq)).2
  exact ⟨x, y, hx, hy, hx.not_aut hy sat ne, hx.not_bf_all hy sat ne⟩

/-- Positive terminal grade supplies one fixed permanent vertex, independent
of the rounds chosen for comparison. -/
theorem exists_permanent_representative (G : SimpleGraph V) :
    letI := TriangleGraph.T2.decode lang G
    letI : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
    ∀ (A : Laws {x // Owner G x}) (c : A.order.Cofinal) {p : ℕ → {x // Owner G x}}
      (hp : MarkedPath p),
      let s := system (l := A) c hp
      s.IsHeight α → 0 < s.K (s.remaining α) → ∃ v, HasSurvivorLabel G v none := by
  let := TriangleGraph.T2.decode lang G
  let : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
  intro A c p hp s height pos
  obtain ⟨x, r, hx, hr⟩ := LevelOneOrbit.exists_permanent_run A c hp height pos
  exact ⟨x.val, A, c, p, hp, x, r, rfl, hx, hr⟩

end VCSimpler.FO.Auxiliary
