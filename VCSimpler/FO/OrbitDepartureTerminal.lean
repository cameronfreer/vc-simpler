module

public import VCSimpler.FO.OrbitDepartureGraph
public import VCSimpler.FO.HeightProcesses

/-! # Permanent representatives in graph realizations -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Auxiliary Auxiliary.Survival Ordinal TauCeti
open scoped Classical ENat

variable {M : NatModel graphTheory} {s : Unsigned.System ℕ} {α : Ordinal.{0}} {k : ℕ∞}

/-- A realization reflects exactly which canonical labels occur, including
absence of a departure. The point in the prescribed system need not have
the same name as the graph vertex. -/
theorem RealizesSystem.exists_label_iff (h : RealizesSystem M s) (z : Stamp) :
    (∃ v, HasSurvivorLabel M.graph v z) ↔ ∃ a, s.label a = z := by
  let := T2.decode Auxiliary.lang M.graph
  let : DecidableEq {x // Owner M.graph x} := Classical.typeDecidableEq _
  obtain ⟨A, c, p, hp, ⟨e⟩⟩ := h
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨_, r, _, _, hr⟩ := (HasSurvivorLabel.iff_run M.graph A c hp).mp hv
    exact ⟨e (point A r), (e.label_eq _).trans hr⟩
  · rintro ⟨a, ha⟩
    obtain ⟨q, rfl⟩ := e.toEquiv.surjective a
    obtain ⟨x, _, hx⟩ := q.out.singleton A
    have eq : point A q.out = q := Quotient.out_eq q
    exact ⟨x.val, A, c, p, hp, x, q.out, rfl, hx, by rw [eq, ← e.label_eq]; exact ha⟩

/-- A positive terminal grade is equivalent to the existence of a permanent
level-one representative in the graph, also when the grade is infinite. -/
theorem TerminalGrade.permanent_iff (h : TerminalGrade M α k) :
    (∃ v, HasSurvivorLabel M.graph v none) ↔ 0 < k := by
  obtain ⟨s, realized, height, rfl⟩ := h
  rw [realized.exists_label_iff]
  refine ⟨?_, height.exists_permanent_label⟩
  rintro ⟨x, hx⟩
  have mem := s.label_none_iff.mp hx
  rw [← s.height_unique height] at mem
  exact pos_of_ne_zero (mt (Unsigned.System.LinearLabels.exhausted_iff s _).mp
    (Set.ne_empty_iff_nonempty.mpr ⟨x, mem⟩))

/-- The same permanent vertex can be compared with a departure at every
earlier round. A single countable depth distinguishes it from all of them. -/
theorem TerminalGrade.permanent_comparisons (h : TerminalGrade M α k) (pos : 0 < k) :
    letI := HubFormulas.model M.graph
    ∃ v, HasSurvivorLabel M.graph v none ∧ ∃ δ : Ordinal.{0}, δ < ω₁ ∧
      ∀ β < α, ∀ d : ℕ+, ∃ w, HasSurvivorLabel M.graph w (some (β, d)) ∧
        (¬ ∃ F : M.graph ≃g M.graph, F v = w) ∧
        ¬ BFEquiv (L := HubFormulas.lang) δ 1 ![v] ![w] := by
  obtain ⟨v, hv⟩ := h.permanent_iff.mpr pos
  obtain ⟨δ, small, sep⟩ := hv.exists_separating_depth M.satisfies
  refine ⟨v, hv, δ, small, fun β lt d => ?_⟩
  obtain ⟨w, hw⟩ := (h.infinite.departure_iff d).mpr lt
  exact ⟨w, hw, hv.not_aut hw M.satisfies (by simp), sep w _ hw (by simp)⟩

end VCSimpler.FO.TriangleGraph.Wide
