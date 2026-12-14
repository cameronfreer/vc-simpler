module

public import VCSimpler.UnionLegal

/-! # Selecting side marks from the installed rows -/

@[expose] public section

namespace VCSimpler.BinaryJoin

variable {splitParts : Prop} [policy : PartPolicy splitParts]

open Piece

variable {X : Type} [DecidableEq X] [Fintype X] {J : BinaryJoin X}

abbrev height (J : BinaryJoin X) (B : Finset X) := max (J.left.grade B) (J.right.grade B)

structure Installed (J : BinaryJoin X) extends J.Rows where
  left_inherits {B} : J.right.minimal B J.overlap → J.left.CopiesRow B (offset B)
  right_inherits {B} : J.left.minimal B J.overlap → J.right.CopiesRow B (offset B)

namespace Installed

variable (a : J.Installed)

def uniform (B : Finset X) := ∀ x ∈ B, a.offset B x = J.height B

def mark (T : Finset X) (C : Piece X) (B : Finset X) : Prop :=
  (¬ J.left.minimal B J.overlap ∧ ¬ J.right.minimal B J.overlap) ∧
  C.grade B = J.height B ∧ (C.HasLow B (a.offset B) (J.height B) ∨
    B = T ∧ a.uniform B ∧ C.CopiesRow B (a.offset B) ∧ (J.protectLeft ∨ C.points = J.right.points))

def marks (T : Finset X) : J.Marks where
  left := a.mark T J.left
  right := a.mark T J.right
  eligible h := h.elim And.left And.left

private theorem laws (T : Finset X) (C D : Piece X)
    (agree : C.AgreeOn D (C.points ∩ D.points))
    (overlap : J.overlap = C.points ∩ D.points)
    (compatible : ∀ B, C.Compatible D B (a.offset B))
    (grade : ∀ B, J.height B = max (C.grade B) (D.grade B))
    (inheritRow : ∀ B, D.minimal B J.overlap → C.CopiesRow B (a.offset B))
    (neither : ∀ B, ¬ C.minimal B J.overlap → ¬ D.minimal B J.overlap →
      ¬ J.left.minimal B J.overlap ∧ ¬ J.right.minimal B J.overlap)
    (mins : ∀ B, J.MinimalOver (a.marks T) B C.points ↔ D.minimal B J.overlap ∨ a.mark T C B) :
    J.SideLaws (a.marks T) a.toRows C := by
  constructor
  · intro B hm
    rcases (mins B).mp hm with hd | mark
    · have hdc := overlap_full agree (overlap ▸ hd)
      refine ⟨((grade B).trans (max_eq_left hdc)).symm.trans (J.tables_grade ..).symm, ?_⟩
      intro x hx hs
      exact ENat.natCast_inj.mp ((a.toRows.entry_on hx).trans (inheritRow B hd x hx hs))
    · refine ⟨mark.2.1.trans (J.tables_grade ..).symm, ?_⟩
      have copies : C.CopiesRow B (a.offset B) := by
        rcases mark.2.2 with low | protect
        · apply copies_of_low (compatible B).1 (mark.2.1 ▸ low)
          simpa only [← grade, ← mark.2.1] using (compatible B).2.2
        · exact protect.2.2.1
      intro x hx hs
      exact ENat.natCast_inj.mp ((a.toRows.entry_on hx).trans (copies x hx hs))
  · intro B hn full x hx hs
    have he : C.grade B = J.height B := full.trans (J.tables_grade ..)
    have hbound := (compatible B).2.2 x hx
    rw [← grade] at hbound
    apply ENat.natCast_inj.mp
    rw [a.toRows.entry_on hx,he]
    apply le_antisymm hbound
    by_contra! low
    have hd : ¬ D.minimal B J.overlap := fun hd => hn ((mins B).mpr (Or.inl hd))
    have hlow : C.HasLow B (a.offset B) (J.height B) := ⟨x,hx,hs,low⟩
    have hc : ¬ C.minimal B J.overlap := by
      intro hc
      have symm : D.AgreeOn C (D.points ∩ C.points) := by rw [Finset.inter_comm]; exact agree.symm
      have hm : C.minimal B (D.points ∩ C.points) := by rw [Finset.inter_comm, ← overlap]; exact hc
      have equal : C.grade B = D.grade B := le_antisymm (overlap_full symm hm)
        (by rw [he,grade]; exact le_max_right ..)
      have h := opposite_minimal_of_mark symm (compatible B).symm hm equal (he ▸ hlow)
      rw [Finset.inter_comm, ← overlap] at h
      exact hd h
    exact hn ((mins B).mpr (Or.inr ⟨neither B hc hd,he,Or.inl hlow⟩))

theorem leftLaws (T : Finset X) : J.SideLaws (a.marks T) a.toRows J.left :=
  a.laws T J.left J.right J.agree rfl a.compatible (fun _ => rfl)
    (fun _ => a.left_inherits) (fun _ hc hd => ⟨hc,hd⟩) (J.minimal_left _)

theorem rightLaws (T : Finset X) : J.SideLaws (a.marks T) a.toRows J.right :=
  a.laws T J.right J.left (by rw [Finset.inter_comm]; exact J.agree.symm) (Finset.inter_comm ..)
    (fun B => (a.compatible B).symm) (fun _ => max_comm ..)
    (fun _ => a.right_inherits) (fun _ hc hd => ⟨hd,hc⟩) (J.minimal_right _)

end Installed
end VCSimpler.BinaryJoin
