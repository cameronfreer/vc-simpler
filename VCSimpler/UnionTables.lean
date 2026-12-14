module

public import VCSimpler.JoinRows
public import VCSimpler.UnionTrace

/-! # Tables on a union with compatible numerical rows -/

@[expose] public section

namespace VCSimpler

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X] [Fintype X]

omit [Fintype X] in
theorem Piece.row_le_offset (C : Piece X) {B : Finset X} {r : X → ℕ∞}
    (hr : C.lawful B r) {x} (hx : x ∈ B) : (C.row B x : ℕ∞) ≤ r x := by
  by_cases hs : x ∈ C.points
  · rw [C.row_on B ⟨x,hs⟩]
    exact Tables.Lawful.row_le hr (i := ⟨x,hs⟩) (C.mem_cut.mpr hx)
  · simp [Piece.row, hs]

namespace BinaryJoin

variable (J : BinaryJoin X)

structure Rows where
  offset : Finset X → X → ℕ∞
  compatible (B) : J.left.Compatible J.right B (offset B)

namespace Rows

variable {J} (rows : J.Rows)

def entry (B : Finset X) (x : X) : ℕ := if x ∈ B then (rows.offset B x).toNat else 0

theorem entry_on {B : Finset X} {x} (hx : x ∈ B) : (rows.entry B x : ℕ∞) = rows.offset B x := by
  rw [entry, ite_eq_left hx]
  exact ENat.natCast_toNat (((rows.compatible B).2.2 x hx).trans_lt (ENat.natCast_lt_top _)).ne

theorem entry_pos {B : Finset X} {x} (hx : x ∈ B) : 0 < rows.entry B x := by
  apply ENat.natCast_lt_natCast.mp
  rw [rows.entry_on hx]
  rcases J.mem_side x with hc | hd
  · exact (ENat.natCast_lt_natCast.mpr (J.left.row_pos B hx hc)).trans_le
      (J.left.row_le_offset (rows.compatible B).1 hx)
  · exact (ENat.natCast_lt_natCast.mpr (J.right.row_pos B hx hd)).trans_le
      (J.right.row_le_offset (rows.compatible B).2.1 hx)

theorem grade_eq (B : Finset X) : B.sup (rows.entry B) = max (J.left.grade B) (J.right.grade B) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    exact ENat.natCast_le_natCast.mp ((rows.entry_on hx).le.trans ((rows.compatible B).2.2 x hx))
  · rw [max_le_iff,J.left.grade_eq_sup,J.right.grade_eq_sup]
    constructor
    all_goals
      apply Finset.sup_le
      intro x hx
      apply le_trans _ (Finset.le_sup (f := rows.entry B) hx)
      apply ENat.natCast_le_natCast.mp
      rw [rows.entry_on hx]
    · exact J.left.row_le_offset (rows.compatible B).1 hx
    · exact J.right.row_le_offset (rows.compatible B).2.1 hx

end Rows

def tables (m : J.Marks) (rows : J.Rows) : Tables X where
  closed := J.closed
  empty_closed := J.closed_empty
  univ_closed := Or.inl rfl
  singleton_closed := J.closed_singleton
  inter_closed := J.closed_inter
  binary hu size := by
    split
    · exact J.binary (by assumption) hu size
    · trivial
  order := J.order m
  row := rows.entry
  row_pos := rows.entry_pos
  row_outside hx := by simp [Rows.entry,hx]

theorem tables_grade (m : J.Marks) (rows : J.Rows) (B : Finset X) :
    (J.tables m rows).grade B = max (J.left.grade B) (J.right.grade B) := rows.grade_eq B

end BinaryJoin
end VCSimpler
