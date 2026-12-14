module

public import VCSimpler.FO.UnsignedLimit

/-! # Finite observations and forced rows on actual covers at a cut -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.Round

open Finset

variable {X I : Type} [DecidableEq X] [Preorder I] (c : Round X I)

/-- One early departure determines the entire capped assignment on its cover. -/
theorem forced_cap {r : X → ℕ∞} (hr : c.Lawful r) {x i} (hx : x ∈ c.points i)
    (early : r x < (c.H i : ℕ∞)) :
    ∀ y ∈ c.points i, min (r y) (c.H i : ℕ∞) = c.entry (c.points i) y := by
  intro y hy
  refine le_antisymm ?_ (le_min (c.row_le (hr i) y) (c.bound i y))
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp
    ((min_le_right (r y) (c.H i : ℕ∞)).trans_lt (ENat.natCast_lt_top _)).ne
  rw [← ht]
  exact c.forced hr hx early hy (ENat.natCast_le_natCast.mp (ht.le.trans (min_le_right ..)))
    (ht.le.trans (min_le_left ..))

variable [IsDirectedOrder I]

/-- On an actual copy, one of the two permitted caps works on the whole root.
The grade is that of the copy, even when its trace has smaller grade. -/
theorem cap_necessary {i : I} {A : Finset X} (sub : A ⊆ c.points i) :
    (∀ x ∈ A, min (c.b x) (c.H i : ℕ∞) = c.entry (c.points i) x) ∨
    (∀ x ∈ A, min (c.b x) (c.H i : ℕ∞) = (c.H i : ℕ∞)) := by
  by_cases low : ∃ x ∈ c.points i, c.b x < (c.H i : ℕ∞)
  · obtain ⟨x, hx, early⟩ := low
    exact .inl fun y hy => c.forced_cap c.legal_b hx early y (sub hy)
  · push Not at low
    exact .inr fun y hy => min_eq_right (low y (sub hy))

/-- Cover the given root and all the observed points. The same finite observations
of the limiting row are then correct on every larger cover. -/
theorem approximate (root : I) (S : Finset X) (m : ℕ)
    (present : ∀ x ∈ S, ∃ i, x ∈ c.points i) :
    ∃ i ≥ root, S ⊆ c.points i ∧ ∀ j ≥ i, ∀ x ∈ S,
      min (c.entry (c.points j) x) (m : ℕ∞) = min (c.b x) m := by
  let _ : Nonempty I := ⟨root⟩
  choose f hf using fun x : S => present x x.property
  obtain ⟨a, ha⟩ := (Set.finite_range f).bddAbove
  obtain ⟨b, hb⟩ := Tables.finite_cap_attained _ c.row_mono S m
  obtain ⟨d, rd, ad⟩ := exists_ge_ge root a
  obtain ⟨i, di, bi⟩ := exists_ge_ge d b
  refine ⟨i, rd.trans di, ?_, fun j ij => hb j (bi.trans ij)⟩
  intro x hx
  have le : f ⟨x, hx⟩ ≤ a := ha (Set.mem_range_self _)
  exact c.grows (le.trans (ad.trans di)) (hf ⟨x, hx⟩)

/-- The grade bound can be chosen independently of the observation cutoff. -/
theorem approximate_high (high : ∀ n, ∃ i, n < c.H i) (root : I) (S : Finset X) (m n : ℕ)
    (present : ∀ x ∈ S, ∃ i, x ∈ c.points i) :
    ∃ i ≥ root, S ⊆ c.points i ∧ n < c.H i ∧ ∀ j ≥ i, ∀ x ∈ S,
      min (c.entry (c.points j) x) (m : ℕ∞) = min (c.b x) m := by
  obtain ⟨a, ra, sa, hit⟩ := c.approximate root S m present
  obtain ⟨b, hb⟩ := high n
  obtain ⟨i, ai, bi⟩ := exists_ge_ge a b
  exact ⟨i, ra.trans ai, sa.trans (c.grows ai), hb.trans_le (c.mono bi),
    fun j ij => hit j (ai.trans ij)⟩

/-- Choose a high cover through a fixed departing point. The same point forces
the row on every cover through it of at least that grade, even on a different copy. -/
theorem trigger_cover (high : ∀ n, ∃ i, n < c.H i) (root : I) (n : ℕ)
    {x a} (hx : x ∈ c.points a) (fin : c.b x ≠ ⊤) :
    ∃ i ≥ root, x ∈ c.points i ∧ n < c.H i ∧ c.b x < (c.H i : ℕ∞) ∧
      ∀ j, x ∈ c.points j → c.H i ≤ c.H j → ∀ y ∈ c.points j,
        c.entry (c.points j) y = min (c.b y) (c.H j : ℕ∞) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp fin
  obtain ⟨d, rd, ad⟩ := exists_ge_ge root a
  obtain ⟨b, hb⟩ := high (max n m)
  obtain ⟨i, di, bi⟩ := exists_ge_ge d b
  have large : max n m < c.H i := hb.trans_le (c.mono bi)
  have early : c.b x < (c.H i : ℕ∞) := by
    rw [← hm]
    exact ENat.natCast_lt_natCast.mpr ((le_max_right ..).trans_lt large)
  refine ⟨i, rd.trans di, c.grows (ad.trans di) hx, (le_max_left ..).trans_lt large,
    early, fun j xj le y hy => ?_⟩
  exact (c.forced_cap c.legal_b xj (early.trans_le (ENat.natCast_le_natCast.mpr le)) y hy).symm

/-- When the copy carries the prescribed row capped at its grade, the triggering
point recovers every finite time and the exact remainder at that grade. -/
theorem recover_departures {i x} (hx : x ∈ c.points i) (early : c.b x < (c.H i : ℕ∞))
    {D : Finset X} (sub : D ⊆ c.points i) {r : X → ℕ∞}
    (small : ∀ y ∈ D, r y ≠ ⊤ → r y < (c.H i : ℕ∞))
    (prescribed : ∀ y ∈ D, c.entry (c.points i) y = min (r y) (c.H i : ℕ∞)) :
    (∀ y ∈ D, r y ≠ ⊤ → c.b y = r y) ∧
    cut D c.b (c.H i) = D.filter (fun y => r y = ⊤) := by
  have agree (y) (hy : y ∈ D) : min (c.b y) (c.H i : ℕ∞) = min (r y) (c.H i : ℕ∞) :=
    (c.forced_cap c.legal_b hx early y (sub hy)).trans (prescribed y hy)
  have finite (y) (hy : y ∈ D) (fin : r y ≠ ⊤) : c.b y = r y := by
    have low := small y hy fin
    have eq := (agree y hy).trans (min_eq_left low.le)
    exact ((min_eq_iff.mp eq).resolve_right (fun e => low.ne e.1.symm)).1
  refine ⟨finite, ?_⟩
  ext y
  rw [cut, Tables.mem_threshold, mem_filter]
  constructor
  · rintro ⟨hy, high⟩
    refine ⟨hy, ?_⟩
    by_contra fin
    rw [finite y hy fin] at high
    exact (small y hy fin).not_ge high
  · rintro ⟨hy, stay⟩
    refine ⟨hy, min_eq_right_iff.mp ?_⟩
    rw [agree y hy, stay, min_eq_right le_top]

end VCSimpler.FO.Unsigned.Round
