module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.WellFounded

/-! # Coding subsets by bipartite graphs with large bicliques

In a halfgraph on a well-order, give row `i` a second copy exactly when `i ∈ s`.
Add a block of universal left vertices and a column adjacent only to that block.
Every column and the universal block have uncountably many copies. Thus the
coded rows are recognizable by their small twin classes, and reverse inclusion
of their neighborhoods recovers the well-order.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open Cardinal

namespace BicliqueCodes

variable {Y : Type} {s t : Set Y}

private abbrev Row (s : Set Y) := Y ⊕ s
private abbrev Vertex (s : Set Y) := (Row s ⊕ Y) ⊕ (Option Y × Y)

private def idx : Row s → Y
  | .inl i => i
  | .inr i => i.val

private abbrev row (r : Row s) : Vertex s := .inl (.inl r)
private abbrev hub (y : Y) : Vertex s := .inl (.inr y)
private abbrev col (j : Option Y) (y : Y) : Vertex s := .inr (j, y)

private theorem size [Infinite Y] (s : Set Y) : Nonempty (Y ≃ Vertex s) := by
  have h := aleph0_le_mk Y
  apply Cardinal.eq.mp
  simp only [Vertex, Row, mk_sum, mk_prod, mk_option, lift_id, add_eq_left h (mk_set_le s),
    add_one_eq h, mul_eq_self h, add_eq_self h]

private theorem large [Uncountable Y] {W : Type} {A : Set W} {f : Y → W}
    (hf : Function.Injective f) (h : ∀ i, f i ∈ A) : ¬ A.Countable :=
  fun hc => Set.not_countable_univ ((hc.preimage hf).mono fun i _ => h i)

private theorem hub_inj : Function.Injective (hub (s := s)) :=
  Sum.inl_injective.comp Sum.inr_injective

private theorem col_inj (j : Option Y) : Function.Injective (col (s := s) j) :=
  fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)

variable [LinearOrder Y]

private def links : (Row s ⊕ Y) → Option Y → Prop
  | .inr _, _ => True
  | .inl _, none => False
  | .inl r, some j => idx r ≤ j

private def adj : Vertex s → Vertex s → Prop
  | .inl l, .inr c => links l c.1
  | .inr c, .inl l => links l c.1
  | _, _ => False

private def graph (s : Set Y) : SimpleGraph (Vertex s) where
  Adj := adj
  symm := ⟨by rintro (x | x) (y | y) h <;> exact h⟩
  loopless := ⟨by rintro (x | x) <;> exact id⟩

private def side (color : Y → Bool) : Vertex s → Option Bool
  | .inl l => some (l.elim (fun a => color (idx a)) (fun _ => false))
  | .inr _ => none

private theorem bipartite (color : Y → Bool) {v w : Vertex s} (h : (graph s).Adj v w) :
    (side color v).isSome ≠ (side color w).isSome := by
  rcases v with v | v <;> rcases w with w | w
  · exact False.elim h
  · exact Bool.false_ne_true.symm
  · exact Bool.false_ne_true
  · exact False.elim h

/-- Each left vertex can be grouped with the universal block, facing any
column to which it is adjacent. A column faces the universal block itself. -/
private theorem biclique [Uncountable Y] {W : Type} {H : SimpleGraph W}
    (e : graph s ≃g H) (v : Vertex s) :
    ∃ A B : Set W, e v ∈ A ∧ ¬ A.Countable ∧ ¬ B.Countable ∧
      ∀ x ∈ A, ∀ y ∈ B, H.Adj x y := by
  have hubs := e.injective.comp hub_inj
  have cols (j : Option Y) := e.injective.comp (col_inj j)
  rcases v with l | ⟨j, z⟩
  · obtain ⟨j, hj⟩ : ∃ j, links l j := by
      rcases l with r | y
      · exact ⟨some (idx r), le_rfl⟩
      · exact ⟨none, trivial⟩
    refine ⟨insert (e (.inl l)) (Set.range (e ∘ hub)), Set.range (e ∘ col j),
      Set.mem_insert _ _, large hubs (fun i => .inr (Set.mem_range_self i)),
      large (cols j) Set.mem_range_self, ?_⟩
    rintro x (rfl | ⟨i, rfl⟩) _ ⟨k, rfl⟩
    · exact e.map_adj_iff.mpr hj
    · exact e.map_adj_iff.mpr trivial
  · refine ⟨Set.range (e ∘ col j), Set.range (e ∘ hub), Set.mem_range_self z,
      large (cols j) Set.mem_range_self, large hubs Set.mem_range_self, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
    exact e.map_adj_iff.mpr trivial

private theorem row_le (a b : Row s) :
    (graph s).neighborSet (row b) ⊆ (graph s).neighborSet (row a) ↔ idx a ≤ idx b := by
  constructor
  · intro h
    exact h (show col (some (idx b)) (idx b) ∈ (graph s).neighborSet (row b) from le_rfl)
  · rintro h (l | ⟨_ | j, y⟩) h'
    · exact False.elim h'
    · exact False.elim h'
    · exact le_trans h h'

private theorem row_twin (r : Row s) (v : Vertex s)
    (h : (graph s).neighborSet v = (graph s).neighborSet (row r)) :
    ∃ a : Row s, v = row a ∧ idx a = idx r := by
  rcases v with (a | y) | c
  · exact ⟨a, rfl, le_antisymm ((row_le a r).mp h.ge) ((row_le r a).mp h.le)⟩
  · have h' : col none y ∈ (graph s).neighborSet (hub y) := trivial
    rw [h] at h'
    exact False.elim h'
  · have h' : col (some (idx r)) (idx r) ∈ (graph s).neighborSet (row r) := le_rfl
    rw [← h] at h'
    exact False.elim h'

private def tag : Vertex s → Bool
  | .inl (.inl r) => r.isLeft
  | _ => false

private theorem small_twins (r : Row s) :
    {v | (graph s).neighborSet v = (graph s).neighborSet (row r)}.Countable := by
  refine Set.MapsTo.countable_of_injOn (f := tag) (t := Set.univ) (fun _ _ => trivial) ?_
    Set.countable_univ
  intro v hv w hw he
  obtain ⟨a, rfl, ha⟩ := row_twin r v hv
  obtain ⟨b, rfl, hb⟩ := row_twin r w hw
  have h := ha.trans hb.symm
  apply congrArg row
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl h
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext h)

private theorem map_le_iff (e : graph s ≃g graph t) {a b : Row s} {c d : Row t}
    (ha : e (row a) = row c) (hb : e (row b) = row d) :
    idx c ≤ idx d ↔ idx a ≤ idx b := by
  rw [← row_le, ← row_le, ← ha, ← hb, ← e.image_neighborSet, ← e.image_neighborSet,
    Set.image_subset_image_iff e.injective]

variable [Uncountable Y]

/-- Only the coded rows have countable twin classes. -/
private theorem map_row (e : graph s ≃g graph t) (r : Row s) :
    ∃ a : Row t, e (row r) = row a := by
  have small : {v | (graph t).neighborSet v = (graph t).neighborSet (e (row r))}.Countable := by
    refine ((small_twins r).image e).mono ?_
    intro v hv
    obtain ⟨u, rfl⟩ := e.surjective v
    refine ⟨u, (Set.image_eq_image e.injective).mp ?_, rfl⟩
    rw [e.image_neighborSet, e.image_neighborSet]
    exact hv
  generalize e (row r) = v at small ⊢
  rcases v with (a | y) | ⟨j, y⟩
  · exact ⟨a, rfl⟩
  · exfalso
    refine large hub_inj ?_ small
    intro i
    change (graph t).neighborSet (hub i) = (graph t).neighborSet (hub y)
    ext (l | c) <;> rfl
  · exfalso
    refine large (col_inj j) ?_ small
    intro i
    change (graph t).neighborSet (col j i) = (graph t).neighborSet (col j y)
    ext (l | c) <;> rfl

variable [WellFoundedLT Y]

/-- Taking one representative per index gives a strictly increasing self-map
of the well-order. Such a map can only move indices upwards. -/
private theorem le_map_idx (e : graph s ≃g graph t) {a : Row s} {b : Row t}
    (hab : e (row a) = row b) : idx a ≤ idx b := by
  choose f hf using map_row e
  have hm : StrictMono (fun i : Y => idx (f (.inl i))) := by
    intro i j hij
    exact lt_of_not_ge fun h => hij.not_ge ((map_le_iff e (hf _) (hf _)).mp h)
  exact (hm.le_apply (x := idx a)).trans ((map_le_iff e (hf _) hab).mpr le_rfl)

private theorem map_idx (e : graph s ≃g graph t) {a : Row s} {b : Row t}
    (hab : e (row a) = row b) : idx a = idx b := by
  apply le_antisymm (le_map_idx e hab)
  apply le_map_idx e.symm
  rw [← hab, RelIso.symm_apply_apply]

/-- All rows at a given index map to its unique copy if the target has only one. -/
private theorem map_singleton (e : graph s ≃g graph t) (a : Row s) (h : idx a ∉ t) :
    e (row a) = row (.inl (idx a)) := by
  obtain ⟨b, hb⟩ := map_row e a
  have he := map_idx e hb
  rw [hb]
  rcases b with j | j
  · exact congrArg (fun i => row (.inl i)) he.symm
  · exact (h (he.symm ▸ j.property)).elim

private theorem subset_of_iso (e : graph s ≃g graph t) : s ⊆ t := by
  intro i hi
  by_contra hn
  have he := (map_singleton e (.inl i) hn).trans (map_singleton e (.inr ⟨i, hi⟩) hn).symm
  cases e.injective he

private def rank (height : Y → ℕ) : Vertex s → ℕ
  | .inl (.inl a) => height (idx a)
  | .inr (some j, _) => height j
  | _ => 0

/-- Realize the codes on any equipotent carrier, retaining one row per index.
Rows outside the coded set are fixed by every automorphism. A monotone height
on the indices gives a lower bound on the ranks of each row's neighbors. -/
theorem with_rows {X : Type} (d : X ≃ Y) (color : Y → Bool)
    (height : Y → ℕ) (mono : Monotone height) :
    ∃ (G : Set Y → SimpleGraph X) (label : Set Y → X → Option Bool)
      (point : Set Y → Y ↪ X) (level : Set Y → X → ℕ),
      (∀ s a b, (G s).Adj a b → (label s a).isSome ≠ (label s b).isSome) ∧
      (∀ s (a : X), ∃ A B : Set X, a ∈ A ∧ ¬ A.Countable ∧ ¬ B.Countable ∧
        ∀ x ∈ A, ∀ y ∈ B, (G s).Adj x y) ∧
      (∀ s t, Nonempty (G s ≃g G t) → s = t) ∧
      (∀ s i, label s (point s i) = some (color i)) ∧
      (∀ s i, level s (point s i) = height i) ∧
      (∀ s (h : G s ≃g G s) i, i ∉ s → h (point s i) = point s i) ∧
      ∀ s x i, (G s).Adj x (point s i) → height i ≤ level s x := by
  let f (s : Set Y) := d.trans (size s).some
  let G (s : Set Y) := (graph s).comap (f s)
  let e (s : Set Y) : G s ≃g graph s := SimpleGraph.Iso.comap (f s) _
  let point (s : Set Y) : Y ↪ X :=
    ⟨fun i => (e s).symm (row (.inl i)), fun _ _ h =>
      Sum.inl.inj (Sum.inl.inj (Sum.inl.inj ((e s).symm.injective h)))⟩
  have at_point (s : Set Y) (i : Y) : e s (point s i) = row (.inl i) :=
    RelIso.apply_symm_apply _ _
  refine ⟨G, fun s a => side color (e s a), point, fun s a => rank height (e s a),
    fun _ _ _ h => bipartite color h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s a
    simpa only [RelIso.symm_apply_apply] using biclique (e s).symm (e s a)
  · rintro s t ⟨h⟩
    have iso : graph s ≃g graph t := ((e s).symm.trans h).trans (e t)
    exact Set.Subset.antisymm (subset_of_iso iso) (subset_of_iso iso.symm)
  · exact fun s i => congrArg (side color) (at_point s i)
  · exact fun s i => congrArg (rank height) (at_point s i)
  · intro s h i hi
    apply (e s).injective
    rw [at_point]
    exact map_singleton (((e s).symm.trans h).trans (e s)) (.inl i) hi
  · intro s x i h
    have edge := (e s).map_adj_iff.mpr h
    rw [at_point] at edge
    change height i ≤ rank height (e s x)
    generalize e s x = v at edge ⊢
    rcases v with l | ⟨_ | j, y⟩
    · exact False.elim edge
    · exact False.elim edge
    · exact mono (show i ≤ j from edge)

end BicliqueCodes

open BicliqueCodes in
/-- On any uncountable domain, code subsets up to graph isomorphism while
keeping every vertex in a biclique with both sides uncountable. -/
theorem biclique_codes (Y : Type) [Uncountable Y] :
    ∃ (G : Set Y → SimpleGraph Y) (side : Set Y → Y → Bool),
      (∀ s, ∀ a b, (G s).Adj a b → side s a ≠ side s b) ∧
      (∀ s (a : Y), ∃ A B : Set Y, a ∈ A ∧ ¬ A.Countable ∧ ¬ B.Countable ∧
        ∀ x ∈ A, ∀ y ∈ B, (G s).Adj x y) ∧
      ∀ s t, Nonempty (G s ≃g G t) → s = t := by
  obtain ⟨order, wf⟩ := exists_wellFoundedLT Y
  obtain ⟨G, label, _, _, diff, dense, sep, _⟩ :=
    with_rows (Equiv.refl Y) (fun _ => false) (fun _ => 0) monotone_const
  exact ⟨G, fun s a => (label s a).isSome, diff, dense, sep⟩

end VCSimpler.FO.TriangleGraph
