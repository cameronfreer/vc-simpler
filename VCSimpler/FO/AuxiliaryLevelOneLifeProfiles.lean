module

public import VCSimpler.FO.AuxiliaryLevelOneLifeHistory

/-! # What matching the singleton supports detects -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {p : ℕ → M} {x : M} {i j : ℕ} {A B : Finset M}

open LevelOneOrbit

variable {L : Laws M} {U V : ℕ → Finset M} {y : M}

/-- A surviving run fills its entire track. -/
theorem run_eq_track (a : Track L p U) (hx : U 0 = {x}) (ex : Rado.E x)
    (r : Run p) (h0 : r.edge 0 = {x}) : r.edge = U := by
  funext j
  exact ((reaches_track_iff a ex hx).mp
    (Reaches.of_history (i := j) ex h0 (fun k _ => r.follows k (Nat.zero_le _)))).2.symm

/-- At the level of single-edge histories, equal finite lifetimes suffice
and any two infinite runs have matching supports. A lift in the infinite
case must also respect the points of the survivor system. -/
theorem matching_supports_iff (a : Track L p U) (b : Track L p V)
    (ex : Rado.E x) (ey : Rado.E y) (hx : U 0 = {x}) (hy : V 0 = {y}) :
    Nonempty (∀ j, ↥(U j) ≃ ↥(V j)) ↔
      (∃ j, DiesAt p x j ∧ DiesAt p y j) ∨
        ((∃ r : Run p, r.edge 0 = {x}) ∧ ∃ s : Run p, s.edge 0 = {y}) := by
  constructor
  · rintro ⟨f⟩
    have eq (j) : (U j).card = (V j).card := by
      simpa using Fintype.card_congr (f j)
    have same (j) : DiesAt p x j ↔ DiesAt p y j := by
      rw [diesAt_track_iff a ex hx,diesAt_track_iff b ey hy,← card_pos,← card_pos,
        ← card_eq_zero,← card_eq_zero,eq,eq]
    by_cases finite : ∃ j, DiesAt p x j
    · obtain ⟨j,d⟩ := finite
      exact .inl ⟨j,d,(same j).mp d⟩
    exact .inr ⟨((never_dies_iff_run L ex).mp (fun j d => finite ⟨j,d⟩)).exists,
      ((never_dies_iff_run L ey).mp (fun j d => finite ⟨j,(same j).mpr d⟩)).exists⟩
  · rintro (⟨j,d,e⟩|⟨⟨r,r0⟩,⟨s,s0⟩⟩)
    · exact (d.history_match e a b hx hy).1
    refine ⟨fun j => Fintype.equivOfCardEq ?_⟩
    have live {z : M} (ez : Rado.E z) (t : Run p) (t0 : t.edge 0 = {z}) :
        (t.edge j).Nonempty :=
      (Reaches.of_history (i := j) ez t0 (fun k _ => t.follows k (Nat.zero_le _))).nonempty
    have ux : (U j).Nonempty := by rw [← run_eq_track a hx ex r r0]; exact live ex r r0
    have vy : (V j).Nonempty := by rw [← run_eq_track b hy ey s s0]; exact live ey s s0
    rw [Fintype.card_coe,Fintype.card_coe,a.size ux,b.size vy]

end VCSimpler.FO.Auxiliary.Survival
