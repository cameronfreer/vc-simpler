module

public import VCSimpler.FO.AuxiliaryLevelOneOrbitHistory

/-! # Exact level-one orbits in a cofinal path model -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival
open Unsigned.System

variable {M : Type} [lang.Structure M] [DecidableEq M] {p q : ℕ → M} {x y : M}

/-- The disjoint alternatives use the number of successful transfers before
the first undefined one, or the orbit of the point of the infinite run. -/
def Criterion (A : Laws M) (c : A.order.Cofinal) {p : ℕ → M} [DecidableEq (Point A p)]
    (hp : MarkedPath p) (x y : M) : Prop :=
  (∃ i, DiesAt p x i ∧ DiesAt p y i) ∨
  ∃ r t : Run p, r.edge 0 = {x} ∧ t.edge 0 = {y} ∧
    ∃ φ : Iso (system (l := A) c hp) (system (l := A) c hp), φ (point A r) = point A t

variable (A : Laws M) (c : A.order.Cofinal) [DecidableEq (Point A p)] (hp : MarkedPath p)

/-- Transport on points with the action on the initial singleton recorded. -/
theorem transport_run [DecidableEq (Point A q)] (hq : MarkedPath q)
    (e : M ≃[lang] M) (eq : e ∘ p = q) (r : Run p) (h : r.edge 0 = {x}) :
    ∃ t : Run q, t.edge 0 = {e x} ∧
      ∃ φ : Iso (system (l := A) c hp) (system (l := A) c hq), φ (point A r) = point A t := by
  subst q
  refine ⟨Transport.run e r,?_,Unsigned.Atlas.systemIso (atlas (l := A) c hp)
    (atlas (l := A) c hq) (Transport.points e A A) (fun k => Transport.chart e A k),
    Transport.points_apply e A A r⟩
  change Transport.mapSet e (r.edge 0) = _
  rw [h,Transport.mapSet,map_singleton]
  rfl

/-- Necessity holds without countability. -/
theorem of_automorphism (hx : Rado.E x) (e : M ≃[lang] M) : Criterion A c hp x (e x) := by
  by_cases dead : ∃ i, DiesAt p x i
  · obtain ⟨i,d⟩ := dead
    exact .inl ⟨i,d,(diesAt_aut_iff A c hp e).mpr d⟩
  obtain ⟨r,hr,_⟩ := (never_dies_iff_run A hx).mp (not_exists.mp dead)
  have eq := (Transport.path e hp).unique hp A.order A.nodes A.marks c
  obtain ⟨t,ht,iso⟩ := transport_run A c hp hp e eq r hr
  exact .inr ⟨r,t,hr,ht,iso⟩

theorem of_criterion [Countable M] (h : Criterion A c hp x y) :
    ∃ e : M ≃[lang] M, e x = y := by
  rcases h with ⟨_,d,e⟩ | ⟨r,t,hx,hy,φ,hit⟩
  · have id : Iso (system (l := A) c hp) (system (l := A) c hp) := by
      refine ⟨Equiv.refl _,?_,?_,?_⟩ <;> simp
    obtain ⟨g,hg,_⟩ := lift_finite id d e
    exact ⟨g,hg⟩
  · obtain ⟨g,hg,_⟩ := lift_survivor φ r t hx hy hit
    exact ⟨g,hg⟩

/-- The full auxiliary automorphism orbit of a level-one edge. The target
can be arbitrary since either alternative forces it to be an edge. -/
theorem automorphism_iff [Countable M] (hx : Rado.E x) :
    (∃ e : M ≃[lang] M, e x = y) ↔ Criterion A c hp x y := by
  refine ⟨?_,of_criterion A c hp⟩
  rintro ⟨e,rfl⟩
  exact of_automorphism A c hp hx e

include A c hp in
omit [DecidableEq (Point A p)] in
/-- Each finite lifetime is a single orbit, including lifetime zero. -/
theorem finite_iff [Countable M] {i : ℕ} (d : DiesAt p x i) :
    (∃ e : M ≃[lang] M, e x = y) ↔ DiesAt p y i := by
  constructor
  · rintro ⟨e,rfl⟩
    exact (diesAt_aut_iff A c hp e).mpr d
  · intro h
    exact of_criterion A c hp (.inl ⟨i,d,h⟩)

/-- The criterion for any two specified runs, with no choice of representatives. -/
theorem survivor_iff [Countable M] (r t : Run p) (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y}) :
    (∃ e : M ≃[lang] M, e x = y) ↔
      ∃ φ : Iso (system (l := A) c hp) (system (l := A) c hp), φ (point A r) = point A t := by
  constructor
  · rintro ⟨e,rfl⟩
    have eq := (Transport.path e hp).unique hp A.order A.nodes A.marks c
    obtain ⟨t',h',hit⟩ := transport_run A c hp hp e eq r hx
    rwa [Run.ext A (h'.trans hy.symm)] at hit
  · intro hit
    exact of_criterion A c hp (.inr ⟨r,t,hx,hy,hit⟩)

end VCSimpler.FO.Auxiliary.LevelOneOrbit
