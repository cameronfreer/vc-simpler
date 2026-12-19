module

public import VCSimpler.FO.ReadStage
public import VCSimpler.FO.ArbitraryCopyTerminal

/-! # Reading a departure from a level-one graph vertex

A pointed match links the singleton edges at the first level. Following
them along the marked path identifies the two points in the induced
block match, so the graph depth tests apply to these particular runs.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Ordinal TauCeti Survival Unsigned.System Unsigned.System.BlockMatch
open Unsigned.System.LinearLabels.Copy
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph

attribute [local instance] decoded centerDec

/-- The coordinates representing runs are paired in every allowed block match. -/
theorem Allowed.rel_singleton {M N I : Type} [lang.Structure M] [lang.Structure N]
    [DecidableEq M] [DecidableEq N] {A : Laws M} {B : Laws N}
    {p : ℕ → M} {q : ℕ → N} [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    {c : A.order.Cofinal} {c' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
    {d : BlockMatch (system c hp) (system c' hq)} {i : ℕ} {a : I → M} {b : I → N}
    (ok : Allowed p q i a b d) (j : I) {r : Run p} {t : Run q}
    (hr : r.edge 0 = {a j}) (ht : t.edge 0 = {b j}) : d.rel (point A r) (point B t) := by
  obtain ⟨m, hm⟩ := ok
  have named : a j ∉ Exceptional.unused M :=
    fun h => h (.vertices 0) (run_vertex A r 0 (hr.symm ▸ mem_singleton_self _))
  let u : generated p i a := ⟨a j, coord_mem p i a j named⟩
  have eq : m.map u = b j := m.coord j named
  refine (hm _ _).mpr ⟨r, t, rfl, rfl, Match.Links.follow A B hp hq (Nat.zero_le i) ?_⟩
  rw [hr, ht, ← eq]
  simpa [Function.comp_def, u] using m.links_list (fun _ : Fin 1 => u)

variable {V : Type} {G : SimpleGraph V} {A : Laws (Center G)}
  {p : ℕ → Center G} {hp : MarkedPath p} {c : A.order.Cofinal}
  {α β ξ : Ordinal.{0}} {r t : Run p} {x y : Center G}
  {n : ℕ} {a b : Fin n → Center G}

private theorem suitable_pair (c : A.order.Cofinal) (hp : MarkedPath p)
    (a b : Fin n → Center G) :
    ∃ i F H, Suitable A p i a F ∧ Suitable A p i b H := by
  obtain ⟨F, _, i, l⟩ := eventually_suitable (A := A) c hp a
  obtain ⟨H, _, k, u⟩ := eventually_suitable (A := A) c hp b
  exact ⟨max i k, F, H, l _ (le_max_left ..), u _ (le_max_right ..)⟩

/-- Reading the cut gives a match containing the prescribed pair of points. -/
theorem Depth.match_singleton (h : Depth ξ a b)
    (height : (system (l := A) c hp).IsHeight α) (le : ξ ≤ α)
    (j : Fin n) (hr : r.edge 0 = {a j}) (ht : t.edge 0 = {b j}) :
    let S := system (l := A) c hp
    ∃ d : BlockMatch S S, d.rel (point A r) (point A t) ∧ Before ξ d := by
  obtain ⟨_, _, _, s, u⟩ := suitable_pair (A := A) c hp a b
  obtain ⟨d, ok, _, _, prior⟩ := read_labels height le h s u
  exact ⟨d, ok.rel_singleton j hr ht, prior⟩

/-- At the stopping cut one reads the full label, including absence. -/
theorem Depth.label_eq (h : Depth α a b) (height : (system (l := A) c hp).IsHeight α)
    (j : Fin n) (hr : r.edge 0 = {a j}) (ht : t.edge 0 = {b j}) :
    (system (l := A) c hp).label (point A r) = (system (l := A) c hp).label (point A t) := by
  obtain ⟨_, pair, prior⟩ := h.match_singleton height le_rfl j hr ht
  exact ((Terminal.agrees_marks_iff_labels height height).mp prior |>.apply pair).symm

/-- A departure strictly before the cut is already determined by the tuple. -/
theorem Depth.departure (h : Depth ξ a b) (height : (system (l := A) c hp).IsHeight α)
    (le : ξ ≤ α) (j : Fin n) (hr : r.edge 0 = {a j}) (ht : t.edge 0 = {b j})
    {d : ℕ+} (lt : β < ξ) (left : (system (l := A) c hp).label (point A r) = some (β, d)) :
    (system (l := A) c hp).label (point A t) = some (β, d) := by
  obtain ⟨_, pair, prior⟩ := h.match_singleton height le j hr ht
  let k : Set.Iio ξ := ⟨β, lt⟩
  exact (encode_eq_some_iff k d _).mp
    ((prior.apply pair).trans ((encode_eq_some_iff k d _).mpr left))

private theorem b_outside {X : Type} [DecidableEq X] (s : Unsigned.System X)
    {R : Set X} {z : X} (hz : z ∉ R) : s.b R z = 0 := by
  apply le_bot_iff.mp
  apply iSup_le
  intro i
  exact ((s.round R).outside i z (fun mem => hz (mem_trace.mp mem).2)).le

/-- One extra move reads the limiting entry, even at the terminal stage. -/
theorem Depth.entry_eq (h : Depth (ξ + 1) a b)
    (height : (system (l := A) c hp).IsHeight α) (le : ξ ≤ α)
    (j : Fin n) (hr : r.edge 0 = {a j}) (ht : t.edge 0 = {b j}) :
    let S := system (l := A) c hp
    S.b (S.remaining ξ) (point A r) = S.b (S.remaining ξ) (point A t) := by
  let S := system (l := A) c hp
  obtain ⟨_, _, _, s, u⟩ := suitable_pair (A := A) c hp a b
  obtain ⟨_, ok, _, _, prior, row⟩ := Reads.row (read_labels height le) h s u
  have pair := ok.rel_singleton j hr ht
  by_cases mem : point A r ∈ S.remaining ξ
  · obtain ⟨k, left, right⟩ := pair
    rw [← left] at mem
    exact left ▸ right ▸ row k mem
  exact (b_outside S mem).trans (b_outside S (mt (prior.present pair).mpr mem)).symm

theorem depth_singleton_iff :
    letI := HubFormulas.model G
    Depth ξ ![x] ![y] ↔ BFEquiv (L := HubFormulas.lang) (ω + 1 + ξ) 1 ![x.val] ![y.val] := by
  have one (z : Center G) : Subtype.val ∘ ![z] = ![z.val] := by
    funext j
    fin_cases j
    rfl
  simp only [Depth, one]

variable (height : (system (l := A) c hp).IsHeight α)
include height

/-- Different canonical labels are distinguished by the stopping cut. -/
theorem not_bf_of_label_ne (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (ne : (system (l := A) c hp).label (point A r) ≠ (system (l := A) c hp).label (point A t)) :
    letI := HubFormulas.model G
    ¬ BFEquiv (L := HubFormulas.lang) (ω + 1 + α) 1 ![x.val] ![y.val] := by
  let := HubFormulas.model G
  intro h
  exact ne ((depth_singleton_iff.mpr h).label_eq height 0 hx hy)

/-- A specified departure separates its representative from every differently
labelled representative one move after the start of that round. -/
theorem not_bf_of_departure_ne (lt : β < α) (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    {d : ℕ+} (hr : (system (l := A) c hp).label (point A r) = some (β, d))
    (ne : (system (l := A) c hp).label (point A t) ≠ some (β, d)) :
    letI := HubFormulas.model G
    ¬ BFEquiv (L := HubFormulas.lang) (ω + 1 + β + 1) 1 ![x.val] ![y.val] := by
  let := HubFormulas.model G
  intro h
  rw [add_assoc (ω + 1)] at h
  exact ne ((depth_singleton_iff.mpr h).departure height (Order.add_one_le_iff.mpr lt)
    0 hx hy (lt_add_one β) hr)

/-- In particular, two different times in round β are distinguished at
graph depth ω + 1 + β + 1, on carriers of any cardinality. -/
theorem not_bf_of_time_ne (lt : β < α) (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    {d e : ℕ+} (hr : (system (l := A) c hp).label (point A r) = some (β, d))
    (ht : (system (l := A) c hp).label (point A t) = some (β, e)) (ne : d ≠ e) :
    letI := HubFormulas.model G
    ¬ BFEquiv (L := HubFormulas.lang) (ω + 1 + β + 1) 1 ![x.val] ![y.val] := by
  apply not_bf_of_departure_ne height lt hx hy hr
  exact fun eq => ne (Prod.mk.inj (Option.some.inj (eq.symm.trans ht))).2

/-- This includes two permanent points with different entries at ξ = α. -/
theorem not_bf_of_b_ne (le : ξ ≤ α) (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (ne : let S := system (l := A) c hp
          S.b (S.remaining ξ) (point A r) ≠ S.b (S.remaining ξ) (point A t)) :
    letI := HubFormulas.model G
    ¬ BFEquiv (L := HubFormulas.lang) (ω + 1 + ξ + 1) 1 ![x.val] ![y.val] := by
  let := HubFormulas.model G
  intro h
  rw [add_assoc (ω + 1)] at h
  exact ne ((depth_singleton_iff.mpr h).entry_eq height le 0 hx hy)

end VCSimpler.FO.Auxiliary.LabelRead
