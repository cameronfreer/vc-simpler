module

public import VCSimpler.FO.ArbitraryCopyMove
public import VCSimpler.FO.AuxiliaryLevelOneOrbit
public import TauCeti.ModelTheory.Scott.Rank
import VCSimpler.FO.TerminalConstruction

/-! # Departures and level-one automorphism orbits

Copy a singleton over the empty root just after its prescribed departure.
The canonical label and all limiting row entries are invariants of the
automorphism orbit of any level-one representative.
-/

@[expose] public section

namespace VCSimpler.FO

open Ordinal

namespace Unsigned.System

open Finset LinearLabels LinearLabels.Copy Union.Rounds

variable {X : Type} [DecidableEq X] {s : System X} {α β ξ : Ordinal.{0}}

/-- A nonempty mark at a cut specifies an actual canonical label. -/
theorem LinearLabels.Copy.encode_eq_some_iff (b : Set.Iio ξ) (d : ℕ+) (z : Stamp) :
    encode ξ z = some (ToType.mk b, d) ↔ z = some (b.val, d) := by
  rcases z with _ | ⟨γ, k⟩
  · simp [encode]
  by_cases lt : γ < ξ
  · simp [encode, lt, (ToType.mk (o := ξ)).injective.eq_iff, Subtype.ext_iff]
  · simp [encode, lt, show γ ≠ b.val from fun eq => lt (eq ▸ b.property)]

theorem IsHeight.label_lt (h : s.IsHeight α) {x : X} {d : ℕ+} (hx : s.label x = some (β,d)) :
    β < α := by
  have act := (s.active_iff β).mpr ⟨x,d.val,s.label_eq_some.mp hx⟩
  by_contra! le
  rw [stable_of_stop h.1 le] at act
  exact h.1 act

theorem IsHeight.permanent_iff (h : s.IsHeight α) (x : X) :
    s.label x = none ↔ x ∈ s.remaining α := by
  rw [s.remaining_iff_present]
  cases he : s.label x with
  | none => exact iff_of_true rfl trivial
  | some p =>
    obtain ⟨β,d⟩ := p
    exact iff_of_false (by simp) (not_le.mpr (h.label_lt he))

/-- Every positive time occurs in every round before the stop. At the cut
just after the round the requested singleton and the empty root both have
final grade zero, so the equal-grade copying clause applies. -/
theorem IsHeight.exists_departure_label [Infinite X] (h : s.IsHeight α)
    (lt : β < α) (d : ℕ+) : ∃ x, s.label x = some (β, d) := by
  let ξ := β + 1
  let b : Set.Iio ξ := ⟨β, lt_add_one β⟩
  let z : Fin 1 → Mark ξ.ToType := fun _ => some (ToType.mk b, d)
  let u : Fin 0 ↪ Fin 1 := Function.Embedding.ofIsEmpty
  let f : Fin 0 ↪ X := Function.Embedding.ofIsEmpty
  have closed : (cardinalBlock 1).part (univ.map u) := by
    exact Or.inl (by simp)
  let i := UnsignedCode.Embedding.pullback (cardinalBlock 1) u closed
  have root : Realizes s (marks s ξ) ((cardinalBlock 1).pullback u) (z ∘ i) f :=
    Realizes.small (Nat.zero_le _) u f (fun x => Fin.elim0 x)
  have tie : Tie i z := by
    simp [Tie, last, z, cardinalBlock, UnsignedCode.Data.pullback]
  have le : ξ ≤ α := Order.add_one_le_iff.mpr lt
  obtain ⟨g, hg, _⟩ := copy_at_cut_of_isHeight (i := i) (z := z) h le root (cardinalBlock.admissible 1)
    (cardinalBlock.singleton _) (.inl tie)
  exact ⟨g 0, (encode_eq_some_iff b d _).mp (hg.label 0)⟩

/-- This includes the case of infinite terminal grade. -/
theorem IsHeight.exists_permanent_label (h : s.IsHeight α) (pos : 0 < s.K (s.remaining α)) :
    ∃ x, s.label x = none := by
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp (mt (exhausted_iff s _).mpr pos.ne')
  exact ⟨x, (h.permanent_iff _).mpr hx⟩

end Unsigned.System

namespace Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language Survival Unsigned.System TauCeti

variable {M : Type} [lang.Structure M] [DecidableEq M]
  (A : Laws M) (c : A.order.Cofinal) {p : ℕ → M} [DecidableEq (Point A p)] (hp : MarkedPath p)
  {x y : M} {r t : Run p} {α β : Ordinal.{0}}

/-- Transport the specified representatives without any countability assumption. -/
theorem survivor_iso_of_aut (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (e : M ≃[lang] M) (hit : e x = y) :
    ∃ φ : Iso (system (l := A) c hp) (system (l := A) c hp), φ (point A r) = point A t := by
  have fixed := (Transport.path e hp).unique hp A.order A.nodes A.marks c
  obtain ⟨u, hu, φ, hφ⟩ := transport_run A c hp hp e fixed r hx
  rw [hit] at hu
  exact ⟨φ, Run.ext A (hu.trans hy.symm) ▸ hφ⟩

/-- Equality of labels includes preservation of absence of a departure. -/
theorem label_eq_of_aut (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (e : M ≃[lang] M) (hit : e x = y) :
    (system (l := A) c hp).label (point A r) = (system (l := A) c hp).label (point A t) := by
  obtain ⟨φ, hφ⟩ := survivor_iso_of_aut A c hp hx hy e hit
  exact (φ.label_eq _).symm.trans (congrArg _ hφ)

/-- Even for two permanent points the limiting row at the stop is an invariant. -/
theorem b_eq_of_aut (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (e : M ≃[lang] M) (hit : e x = y) (ξ : Ordinal.{0}) :
    let s := system (l := A) c hp
    s.b (s.remaining ξ) (point A r) = s.b (s.remaining ξ) (point A t) := by
  obtain ⟨φ, hφ⟩ := survivor_iso_of_aut A c hp hx hy e hit
  exact (φ.b_eq (φ.remaining_iff ξ) _).symm.trans (congrArg _ hφ)

theorem not_aut_of_label_ne (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (ne : (system (l := A) c hp).label (point A r) ≠ (system (l := A) c hp).label (point A t)) :
    ¬ ∃ e : M ≃[lang] M, e x = y := by
  rintro ⟨e, hit⟩
  exact ne (label_eq_of_aut A c hp hx hy e hit)

variable [Countable M] in
/-- Distinct labels rule out agreement at every depth in the auxiliary language. -/
theorem not_bf_all_of_label_ne (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (ne : (system (l := A) c hp).label (point A r) ≠ (system (l := A) c hp).label (point A t)) :
    ¬ ∀ δ : Ordinal.{0}, BFEquiv (L := lang) δ 1 ![x] ![y] := by
  intro all
  obtain ⟨e, eq⟩ := bfEquiv_all_iff_exists_equiv_comp_eq.mp all
  exact ne (label_eq_of_aut A c hp hx hy e (congrFun eq 0))

/-- Choose a level-one representative of one fixed permanent point. -/
theorem exists_permanent_run (h : (system (l := A) c hp).IsHeight α)
    (pos : let s := system (l := A) c hp; 0 < s.K (s.remaining α)) :
    ∃ (x : M) (r : Run p), r.edge 0 = {x} ∧ (system (l := A) c hp).label (point A r) = none := by
  obtain ⟨a, ha⟩ := h.exists_permanent_label pos
  obtain ⟨x, _, hx⟩ := a.out.singleton A
  exact ⟨x, a.out, hx, (congrArg (system (l := A) c hp).label (Quotient.out_eq a)).trans ha⟩

variable [Infinite (Point A p)]

/-- The representative is an actual singleton at index zero, for any prescribed time. -/
theorem exists_departure_run (h : (system (l := A) c hp).IsHeight α)
    (lt : β < α) (d : ℕ+) :
    ∃ (x : M) (r : Run p), r.edge 0 = {x} ∧
      (system (l := A) c hp).label (point A r) = some (β, d) := by
  obtain ⟨a, ha⟩ := h.exists_departure_label lt d
  obtain ⟨x, _, hx⟩ := a.out.singleton A
  exact ⟨x, a.out, hx, (congrArg (system (l := A) c hp).label (Quotient.out_eq a)).trans ha⟩

/-- Two representatives in the same model leave in the same round at different times.
Their records are both blank up to the start of that round. -/
theorem exists_departure_pair (h : (system (l := A) c hp).IsHeight α) (lt : β < α) :
    ∃ (x y : M) (r t : Run p), r.edge 0 = {x} ∧ t.edge 0 = {y} ∧
      (system (l := A) c hp).label (point A r) = some (β, 1) ∧
      (system (l := A) c hp).label (point A t) = some (β, 2) ∧
      ¬ ∃ e : M ≃[lang] M, e x = y := by
  obtain ⟨x, r, hx, hr⟩ := exists_departure_run A c hp h lt 1
  obtain ⟨y, t, hy, ht⟩ := exists_departure_run A c hp h lt 2
  refine ⟨x, y, r, t, hx, hy, hr, ht, not_aut_of_label_ne A c hp hx hy ?_⟩
  rw [hr, ht]
  exact fun eq => (by decide : (1 : ℕ+) ≠ 2) (Prod.mk.inj (Option.some.inj eq)).2

end Auxiliary.LevelOneOrbit

end VCSimpler.FO
