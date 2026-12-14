module

public import VCSimpler.FO.Signed

/-! # All-positive signed markers for the order construction -/

@[expose] public section

namespace VCSimpler.FO.Signed.MarkerBlock

open Finset
attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable (n : ℕ)

/-- Only the whole row has an exceptional entry, at the distinguished point. -/
def block : Block (Fin (n + 2)) where
  part A := A = univ ∨ A.card ≤ 1
  inter := by
    intro A D a d
    rcases a with rfl | small
    · simpa using d
    · exact Or.inr ((card_le_card inter_subset_left).trans small)
  pos B := B
  sub _ := Subset.refl _
  live h := h
  empty_part := Or.inr (by simp)
  whole := Or.inl rfl
  single _ := Or.inr (by simp)
  mag B x := if x ∈ B then if B = univ ∧ x = 0 then 1 else B.card else 0
  positive := by
    intro B x hx
    rw [ite_eq_left hx]
    split
    · exact Nat.zero_lt_one
    · exact card_pos.mpr ⟨x, hx⟩
  bounded := by
    intro B x hx
    rw [ite_eq_left hx]
    split
    · exact card_pos.mpr ⟨x, hx⟩
    · exact le_rfl
  outside hx := ite_eq_right hx

variable {n} {B V W : Finset (Fin (n + 2))}

@[simp] theorem pos (B : Finset (Fin (n + 2))) : (block n).pos B = B := rfl

theorem change_iff : (block n).Change B W ↔ W ⊆ B :=
  ⟨And.left, fun h => ⟨h, fun _ _ sub => sub⟩⟩

theorem proper_row (h : B ≠ univ) {x} (hx : x ∈ B) :
    (block n).mag B x = B.card := by
  simp [block, hx, h]

theorem whole_row (x : Fin (n + 2)) :
    (block n).mag univ x = if x = 0 then 1 else n + 2 := by
  simp [block]

theorem proper_part (hv : (block n).part V) (h : V ≠ univ) : V.card ≤ 1 :=
  Or.resolve_left hv h

/-- This also covers the admission tests inside every inherited part.
Any requested copy has empty domain, hence so does its root. -/
theorem admission_size {F : Finset (Fin (n + 2))} (hv : (block n).part V)
    (lt : V ⊂ F) {X : Type} [Fintype X] (size : Fintype.card X < V.card) :
    IsEmpty X := by
  have small := proper_part hv (fun e => lt.2 (e.symm ▸ subset_univ F))
  exact Fintype.card_eq_zero_iff.mp (by omega)

theorem grade (B : Finset (Fin (n + 2))) : (block n).tables.grade B = B.card := by
  apply Nat.le_antisymm (Finset.sup_le fun _ hx => (block n).bounded hx)
  by_cases h : B = univ
  · subst B
    let z : Fin (n + 2) := ⟨1, by omega⟩
    have nz : z ≠ 0 := by simp [z]
    have le := (block n).tables.row_le_grade (mem_univ z)
    change (block n).mag univ z ≤ _ at le
    rw [whole_row, ite_eq_right nz] at le
    rw [card_univ, Fintype.card_fin]
    exact le
  · rcases B.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · exact (proper_row h hx).symm.le.trans ((block n).tables.row_le_grade hx)

@[simp] theorem whole_grade (n : ℕ) : (block n).tables.grade univ = n + 2 := by
  simp [grade]

/-- All threshold inclusions are allowed, so only the cap needs checking. -/
private theorem lawful_of_cap {r : Fin (n + 2) → ℕ∞}
    (cap : (block n).tables.Permitted B
      (fun x => min (r x) ((block n).tables.grade B : ℕ∞))) :
    (block n).tables.Lawful B r := by
  refine ⟨cap, change_iff.mpr (filter_subset _ _), fun k _ => change_iff.mpr ?_⟩
  intro x hx
  obtain ⟨hb, le⟩ := Tables.mem_threshold.mp hx
  exact Tables.mem_threshold.mpr ⟨hb, (ENat.natCast_le_natCast.mpr (Nat.le_succ k)).trans le⟩

theorem legal (n : ℕ) : (block n).Legal where
  lift := by
    intro V R B _ hr
    have sub : R ⊆ V := hr.1.trans inter_subset_right
    exact ⟨R, change_iff.mpr (hr.1.trans inter_subset_left), inter_eq_left.mpr sub, sub⟩
  row := by
    intro V B hv
    apply lawful_of_cap
    by_cases h : V = univ
    · rw [h, inter_univ]
      exact Or.inl fun _ hx =>
        min_eq_left (ENat.natCast_le_natCast.mpr ((block n).tables.row_le_grade hx))
    · refine Or.inr fun x hx => min_eq_right (ENat.natCast_le_natCast.mpr ?_)
      rw [grade]
      exact (card_le_card inter_subset_right).trans
        ((proper_part hv h).trans ((block n).positive (mem_inter.mp hx).1))
  keep := by
    intro V B _ hb
    rw [inter_eq_left.mpr (show B ⊆ V from hb)]
    exact ⟨rfl, fun _ _ => rfl, rfl⟩

/-- One round with all departures finite. -/
def schedule (n : ℕ) (x : Fin (n + 2)) : ℕ∞ := (block n).mag univ x

theorem schedule_offset (x : Fin (n + 2)) :
    schedule n x = ↑(if x = 0 then 1 else n + 2 : ℕ) := by
  unfold schedule
  rw [whole_row]

theorem schedule_lawful (n : ℕ) : (block n).tables.Lawful univ (schedule n) := by
  unfold schedule
  simpa only [inter_univ] using (legal n).row (B := univ) (block n).whole

theorem positive_low (n : ℕ) :
    0 ∈ (block n).pos univ ∧ schedule n 0 = 1 ∧
    schedule n 0 < (block n).tables.grade univ := by
  simp only [pos, mem_univ, schedule, whole_row, ite_true, Nat.cast_one, whole_grade, true_and]
  exact_mod_cast (show 1 < n + 2 by omega)

theorem low_entry (n : ℕ) :
    ∃ x ∈ (block n).pos univ, (block n).mag univ x < (block n).tables.grade univ := by
  refine ⟨0, (positive_low n).1, ?_⟩
  exact ENat.natCast_lt_natCast.mp (positive_low n).2.2

theorem schedule_exhausts (n : ℕ) : Tables.threshold univ (schedule n) ⊤ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact ENat.natCast_ne_top _ ((Tables.mem_threshold.mp hx).2.antisymm' le_top)

variable {X : Type} [DecidableEq X] [Fintype X] {p : Block X}
  {S : Finset X} {f : Fin (n + 2) ↪ X} {r : X → ℕ∞}

/-- For a copy of the marker it suffices to know that its image is a part
and that the whole marker row was inherited. No other rows are needed. -/
theorem grade_lower_bound (hp : p.Legal) (part : p.part (univ.map f))
    (row : ∀ x, p.mag (univ.map f) (f x) = (block n).mag univ x)
    (sub : univ.map f ⊆ S) : n + 2 ≤ p.tables.grade S := by
  have mono := hp.weak.grade_trace_le (B := S) (V := univ.map f) part
  rw [inter_eq_right.mpr sub] at mono
  rw [← whole_grade n]
  apply Finset.sup_le
  intro x hx
  change (block n).mag univ x ≤ _
  rw [← row]
  exact (p.tables.row_le_grade (mem_map.mpr ⟨x, hx, rfl⟩)).trans mono

/-- In the current remainder, the distinguished departure rules out
the constant cap. All the other marker offsets may be left unspecified. -/
theorem forces_cap (hp : p.Legal) (part : p.part (univ.map f))
    (row : ∀ x, p.mag (univ.map f) (f x) = (block n).mag univ x)
    (sub : univ.map f ⊆ S) (law : p.tables.Lawful S r) (early : r (f 0) = 1) :
    n + 2 ≤ p.tables.grade S ∧
    ∀ y ∈ S, min (r y) (p.tables.grade S : ℕ∞) = p.mag S y := by
  have bound := grade_lower_bound hp part row sub
  refine ⟨bound, p.tables.low_forces_row law (sub (mem_map.mpr ⟨0, mem_univ _, rfl⟩)) ?_⟩
  rw [early]
  exact_mod_cast (show 1 < p.tables.grade S by omega)

/-- A vertex scheduled in a later round has infinite offset this round.
Its current magnitude therefore realizes the entire grade. -/
theorem survivor_magnitude (hp : p.Legal) (part : p.part (univ.map f))
    (row : ∀ x, p.mag (univ.map f) (f x) = (block n).mag univ x)
    (sub : univ.map f ⊆ S) (law : p.tables.Lawful S r)
    (agree : ∀ x, r (f x) = schedule n x) {y : X} (hy : y ∈ S) (later : r y = ⊤) :
    p.mag S y = p.tables.grade S ∧ n + 2 ≤ p.mag S y := by
  obtain ⟨bound, cap⟩ := forces_cap hp part row sub law
    ((agree 0).trans (positive_low n).2.1)
  have eq := cap y hy
  rw [later, min_eq_right le_top] at eq
  have h : p.mag S y = p.tables.grade S := by exact_mod_cast eq.symm
  exact ⟨h, bound.trans h.ge⟩

end VCSimpler.FO.Signed.MarkerBlock
