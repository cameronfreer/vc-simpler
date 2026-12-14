module

public import VCSimpler.UnionMarks

/-! # Legality of the installed profiles in the marked union -/

@[expose] public section

namespace VCSimpler

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X] [Fintype X]

omit [Fintype X] in
theorem Piece.threshold_thin (C : Piece X) {B r} (hr : C.lawful B r)
    {n : ℕ} (hn : C.grade B ≤ n) : C.thin (Tables.threshold B r n) B := by
  induction n, hn using Nat.le_induction with
  | base => exact (C.lawful_iff.mp hr).2.1
  | succ n hn ih => exact C.tables.order.le_trans _ _ _ ((C.lawful_iff.mp hr).2.2 n hn) ih

namespace BinaryJoin.Installed

variable {J : BinaryJoin X} (a : J.Installed) (T : Finset X)

include a in
private theorem grade_pos {B : Finset X} (h : B.Nonempty) : 0 < J.height B := by
  obtain ⟨x,hx⟩ := h
  rw [BinaryJoin.height, ← a.toRows.grade_eq]
  exact (a.toRows.entry_pos hx).trans_le (Finset.le_sup hx)

theorem empty_thin (B : Finset X) : (J.order (a.marks T)).le ∅ B := by
  have empty (C : Piece X) : C.thin ∅ B := by
    have h : C.cut ∅ = ∅ := by ext x; simp
    simpa only [Piece.thin,h] using Tables.empty_thin C.legal (C.cut B)
  apply (J.order_iff ..).mpr
  refine ⟨empty _,empty _,?_⟩
  by_cases he : ∅ = B
  · exact Or.inl he
  have hp := a.grade_pos (Finset.ne_empty_iff_nonempty.mp (Ne.symm he))
  have loss (C : Piece X) (hm : a.mark T C B) : ∅ ∩ C.points ≠ B ∩ C.points := by
    intro eq
    have hc : C.cut B = ∅ := by
      have e : C.cut B = C.cut ∅ := C.cut_eq_iff.mpr eq.symm
      rw [e]; ext x; simp
    have hg : C.grade B = 0 := by simp [Piece.grade,hc]
    exact hp.ne' (hm.2.1.symm.trans hg)
  exact Or.inr ⟨loss _, loss _⟩

theorem row_start (B : Finset X) :
    (J.order (a.marks T)).le (Tables.threshold B (a.offset B) (J.height B)) B := by
  let H := J.height B
  let S := Tables.threshold B (a.offset B) H
  apply (J.order_iff ..).mpr
  refine ⟨J.left.threshold_thin (a.compatible B).1 (le_max_left ..),
    J.right.threshold_thin (a.compatible B).2.1 (le_max_right ..), ?_⟩
  by_cases he : S = B
  · exact Or.inl he
  have loss (C : Piece X) (hm : a.mark T C B) : S ∩ C.points ≠ B ∩ C.points := by
    rcases hm.2.2 with ⟨x,hx,hs,low⟩ | protect
    · intro eq
      have mem : x ∈ S := (Finset.mem_inter.mp (eq.symm ▸ Finset.mem_inter.mpr ⟨hx,hs⟩)).1
      exact low.not_ge (Tables.mem_threshold.mp mem).2
    · apply (he ?_).elim
      ext x
      exact ⟨fun h => (Tables.mem_threshold.mp h).1,
        fun h => Tables.mem_threshold.mpr ⟨h,(protect.2.1 x h).ge⟩⟩
  exact Or.inr ⟨loss _,loss _⟩

theorem legal : (J.tables (a.marks T) a.toRows).Legal := by
  apply legal_of_side_laws (a.leftLaws T) (a.rightLaws T)
  intro B
  let p := J.tables (a.marks T) a.toRows
  apply Tables.lawful_congr (r := a.offset B) (fun x hx => (a.toRows.entry_on hx).symm)
  have hg : p.grade B = J.height B := J.tables_grade ..
  have bound := (a.compatible B).2.2
  refine ⟨Or.inl (fun x hx => ?_),?_,?_⟩
  · change min _ (p.grade B : ℕ∞) = _
    rw [hg,min_eq_left (bound x hx)]
    exact (a.toRows.entry_on hx).symm
  · change (J.order _).le (Tables.threshold B (a.offset B) (p.grade B)) B
    rw [hg]; exact a.row_start T B
  · intro n hn
    have smaller : (J.height B : ℕ∞) < ((n+1 : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.lt_succ_of_le (hg ▸ hn)
    have eq : Tables.threshold B (a.offset B) (n+1 : ℕ) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hb,hle⟩ := Tables.mem_threshold.mp hx
      exact smaller.not_ge (hle.trans (bound x hb))
    rw [eq]; exact a.empty_thin T _

end BinaryJoin.Installed
end VCSimpler
