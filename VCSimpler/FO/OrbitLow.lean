module

public import VCSimpler.FO.OrbitLowSystem
public import VCSimpler.FO.OrbitDeparture

/-! # Distinct level-one orbits among permanent survivors

At a low stop, two permanent points have different terminal entries. Their
level-one representatives have identical labels and lie in different orbits.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language Survival

variable {M : Type} [lang.Structure M] [DecidableEq M]
  (A : Laws M) (c : A.order.Cofinal) {p : ℕ → M} [DecidableEq (Point A p)] (hp : MarkedPath p)
  {α : Ordinal.{0}}

/-- Any cut witnessing different limiting entries separates these two orbits. -/
theorem not_aut_of_b_ne {x y : M} {r t : Run p} (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (ne : let s := system (l := A) c hp
          s.b (s.remaining α) (point A r) ≠ s.b (s.remaining α) (point A t)) :
    ¬ ∃ e : M ≃[lang] M, e x = y := by
  rintro ⟨e, hit⟩
  exact ne (b_eq_of_aut A c hp hx hy e hit α)

variable [Infinite (Point A p)]

/-- The first representative has a low terminal entry, the second has a full one. -/
theorem exists_low_pair_entries (height : (system (l := A) c hp).IsHeight α)
    (low : let s := system (l := A) c hp
           ∃ z ∈ s.remaining α, s.b (s.remaining α) z < s.K (s.remaining α)) :
    let s := system (l := A) c hp
    ∃ (x y : M) (r t : Run p), r.edge 0 = {x} ∧ t.edge 0 = {y} ∧
      s.label (point A r) = none ∧ s.label (point A t) = none ∧
      s.b (s.remaining α) (point A r) < s.K (s.remaining α) ∧
      s.b (s.remaining α) (point A t) = s.K (s.remaining α) ∧
      x ≠ y ∧ ¬ ∃ e : M ≃[lang] M, e x = y := by
  let s := system (l := A) c hp
  obtain ⟨b, hb, full⟩ := height.exists_full_of_low low
  obtain ⟨a, ha, lt⟩ := low
  obtain ⟨x, _, hx⟩ := a.out.singleton A
  obtain ⟨y, _, hy⟩ := b.out.singleton A
  have permanent (z : Point A p) (hz : z ∈ s.remaining α) :
      s.label (point A z.out) = none := by
    rw [show point A z.out = z from Quotient.out_eq z, height.permanent_iff]
    exact hz
  have left : s.b (s.remaining α) (point A a.out) < s.K (s.remaining α) := by
    rw [show point A a.out = a from Quotient.out_eq a]
    exact lt
  have right : s.b (s.remaining α) (point A b.out) = s.K (s.remaining α) := by
    rw [show point A b.out = b from Quotient.out_eq b]
    exact full
  have sep := not_aut_of_b_ne A c hp hx hy (α := α) (left.trans_eq right.symm).ne
  exact ⟨x, y, a.out, b.out, hx, hy, permanent a ha, permanent b hb, left, right,
    fun eq => sep ⟨FirstOrder.Language.Equiv.refl lang M, eq⟩, sep⟩

/-- The permanent analogue of `exists_departure_pair`, with the same witness order. -/
theorem exists_low_pair (height : (system (l := A) c hp).IsHeight α)
    (low : let s := system (l := A) c hp
           ∃ z ∈ s.remaining α, s.b (s.remaining α) z < s.K (s.remaining α)) :
    ∃ (x y : M) (r t : Run p), r.edge 0 = {x} ∧ t.edge 0 = {y} ∧
      (system (l := A) c hp).label (point A r) = none ∧
      (system (l := A) c hp).label (point A t) = none ∧
      ¬ ∃ e : M ≃[lang] M, e x = y := by
  obtain ⟨x, y, r, t, hx, hy, hr, ht, _, _, _, sep⟩ :=
    exists_low_pair_entries A c hp height low
  exact ⟨x, y, r, t, hx, hy, hr, ht, sep⟩

end VCSimpler.FO.Auxiliary.LevelOneOrbit
