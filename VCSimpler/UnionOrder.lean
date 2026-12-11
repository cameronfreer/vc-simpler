module

public import VCSimpler.MaskJoin

/-! # The marked order on the masks of a free union -/

@[expose] public section

namespace VCSimpler

structure BinaryJoin (X : Type) [DecidableEq X] [Fintype X] where
  left : Piece X
  right : Piece X
  cover : left.points ∪ right.points = Finset.univ
  left_step : left.points.card + 1 = Fintype.card X
  right_step : right.points.card + 1 = Fintype.card X
  protectLeft : Prop
  agree : left.AgreeOn right (left.points ∩ right.points)

namespace BinaryJoin

open Piece

variable {X : Type} [DecidableEq X] [Fintype X] (J : BinaryJoin X)

abbrev overlap := J.left.points ∩ J.right.points
abbrev equiv := maskEquiv J.agree J.cover

structure Marks where
  left : Finset X → Prop
  right : Finset X → Prop
  eligible {B} : left B ∨ right B → ¬ J.left.minimal B J.overlap ∧ ¬ J.right.minimal B J.overlap

theorem minimal_rightTrace_iff (b : J.right.tables.Mask) :
    TraceMap.Minimal (rightTrace J.agree).trace b ↔
      J.right.tables.MinimalOver b.carrier (J.right.cut J.overlap) := by
  rw [← J.right.tables.minimal_traceMap_iff J.right.legal J.agree.right_closed.2]
  constructor
  · intro hm w hw he
    exact hm w hw (congrArg (rootIso J.agree.symm) he)
  · intro hm w hw he
    exact hm w hw ((rootIso J.agree.symm).injective he)

def productMarks (m : J.Marks) : TraceMap.Join.Marks (J.left.trace J.agree.left_closed)
    (rightTrace J.agree) where
  onLeft b := m.left (unionMask b)
  onRight b := m.right (unionMask b)
  eligible {b} h := by
    have hm := m.eligible h
    constructor
    · intro hmin
      apply hm.1
      change J.left.tables.MinimalOver (J.left.cut (unionMask b)) _
      rw [cut_union_left]
      exact (J.left.tables.minimal_traceMap_iff J.left.legal _ _).mp hmin
    · intro hmin
      apply hm.2
      change J.right.tables.MinimalOver (J.right.cut (unionMask b)) _
      rw [cut_union_right]
      exact (J.minimal_rightTrace_iff _).mp hmin

@[instance_reducible] def order (m : J.Marks) : PartialOrder (Finset X) := by
  let _ := TraceMap.Join.markedOrder (J.productMarks m)
  exact PartialOrder.lift J.equiv J.equiv.injective

theorem order_iff (m : J.Marks) (W B : Finset X) :
    (J.order m).le W B ↔ J.left.thin W B ∧ J.right.thin W B ∧
      (W = B ∨ (m.left B → W ∩ J.left.points ≠ B ∩ J.left.points) ∧
                (m.right B → W ∩ J.right.points ≠ B ∩ J.right.points)) := by
  change (_ ∧ _) ↔ _
  have eqL : (J.equiv W).val.1 = (J.equiv B).val.1 ↔ W ∩ J.left.points = B ∩ J.left.points :=
    (Tables.Mask.ext_iff).trans J.left.cut_eq_iff
  have eqR : (J.equiv W).val.2 = (J.equiv B).val.2 ↔ W ∩ J.right.points = B ∩ J.right.points :=
    (Tables.Mask.ext_iff).trans J.right.cut_eq_iff
  have inv : unionMask (J.equiv B) = B := J.equiv.symm_apply_apply B
  change ((J.left.thin W B ∧ J.right.thin W B) ∧
    (J.equiv W = J.equiv B ∨ (m.left (unionMask (J.equiv B)) → _) ∧
    (m.right (unionMask (J.equiv B)) → _))) ↔ _
  simp only [inv, Equiv.apply_eq_iff_eq, TraceMap.Join.left, TraceMap.Join.right, ne_eq, eqL, eqR, and_assoc]

theorem subset_of_le {m : J.Marks} {W B : Finset X} (hw : (J.order m).le W B) : W ⊆ B := by
  have he := (J.order_iff m W B).mp hw
  intro x hx
  rcases Finset.mem_union.mp (J.cover.symm ▸ Finset.mem_univ x) with hc | hd
  · exact J.left.mem_cut.mp (Tables.subset_of_thin J.left.legal he.1
      ((J.left.mem_cut (x := ⟨x,hc⟩)).mpr hx))
  · exact J.right.mem_cut.mp (Tables.subset_of_thin J.right.legal he.2.1
      ((J.right.mem_cut (x := ⟨x,hd⟩)).mpr hx))

def MinimalOver (m : J.Marks) (B V : Finset X) : Prop :=
  ∀ W, (J.order m).le W B → W ∩ V = B ∩ V → W = B

theorem minimal_left (m : J.Marks) (B : Finset X) :
    J.MinimalOver m B J.left.points ↔ J.right.minimal B J.overlap ∨ m.left B := by
  have h := TraceMap.Join.minimal_marked_left (J.productMarks m) (J.equiv B)
  change _ ↔ TraceMap.Minimal (rightTrace J.agree).trace _ ∨ m.left (unionMask (J.equiv B)) at h
  rw [J.minimal_rightTrace_iff, show unionMask (J.equiv B) = B from J.equiv.symm_apply_apply B] at h
  refine Iff.trans ?_ h
  constructor
  · intro hm w hw he
    obtain ⟨W,rfl⟩ := J.equiv.surjective w
    exact congrArg J.equiv (hm W hw (J.left.cut_eq_iff.mp (congrArg Tables.Mask.carrier he)))
  · intro hm W hw he
    exact J.equiv.injective (hm _ hw (Tables.Mask.ext (J.left.cut_eq_iff.mpr he)))

theorem minimal_right (m : J.Marks) (B : Finset X) :
    J.MinimalOver m B J.right.points ↔ J.left.minimal B J.overlap ∨ m.right B := by
  have h := TraceMap.Join.minimal_marked_right (J.productMarks m) (J.equiv B)
  change _ ↔ TraceMap.Minimal (J.left.trace J.agree.left_closed).trace _ ∨
    m.right (unionMask (J.equiv B)) at h
  rw [J.left.tables.minimal_traceMap_iff, show unionMask (J.equiv B) = B from J.equiv.symm_apply_apply B] at h
  refine Iff.trans ?_ h
  constructor
  · intro hm w hw he
    obtain ⟨W,rfl⟩ := J.equiv.surjective w
    exact congrArg J.equiv (hm W hw (J.right.cut_eq_iff.mp (congrArg Tables.Mask.carrier he)))
  · intro hm W hw he
    exact J.equiv.injective (hm _ hw (Tables.Mask.ext (J.right.cut_eq_iff.mpr he)))

theorem lift_left (m : J.Marks) {R B : Finset X} (hr : J.left.thin R B) :
    ∃ W, (J.order m).le W B ∧ W ∩ J.left.points = R ∩ J.left.points := by
  obtain ⟨w, hw, he⟩ := TraceMap.Join.lift_left (J.productMarks m) (b := J.equiv B)
    (c := ⟨J.left.cut R⟩) hr
  obtain ⟨W,rfl⟩ := J.equiv.surjective w
  exact ⟨W,hw,J.left.cut_eq_iff.mp (congrArg Tables.Mask.carrier he)⟩

theorem lift_right (m : J.Marks) {R B : Finset X} (hr : J.right.thin R B) :
    ∃ W, (J.order m).le W B ∧ W ∩ J.right.points = R ∩ J.right.points := by
  obtain ⟨w, hw, he⟩ := TraceMap.Join.lift_right (J.productMarks m) (b := J.equiv B)
    (d := ⟨J.right.cut R⟩) hr
  obtain ⟨W,rfl⟩ := J.equiv.surjective w
  exact ⟨W,hw,J.right.cut_eq_iff.mp (congrArg Tables.Mask.carrier he)⟩

end BinaryJoin
end VCSimpler
