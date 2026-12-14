module

public import VCSimpler.Ambient

/-! # The marked order on the masks of a free union -/

@[expose] public section

namespace VCSimpler

variable {splitParts : Prop} [policy : PartPolicy splitParts]

structure BinaryJoin (X : Type) [DecidableEq X] [Fintype X] where
  left : Piece X
  right : Piece X
  cover : left.points ∪ right.points = Finset.univ
  left_step : splitParts → left.points.card + 1 = Fintype.card X
  right_step : splitParts → right.points.card + 1 = Fintype.card X
  protectLeft : Prop
  agree : left.AgreeOn right (left.points ∩ right.points)

namespace BinaryJoin

open Piece

variable {X : Type} [DecidableEq X] [Fintype X] (J : BinaryJoin X)

abbrev overlap := J.left.points ∩ J.right.points

structure Marks where
  left : Finset X → Prop
  right : Finset X → Prop
  eligible {B} : left B ∨ right B → ¬ J.left.minimal B J.overlap ∧ ¬ J.right.minimal B J.overlap

def Step (C D : Piece X) (L R : Finset X → Prop) (W B : Finset X) :=
  C.thin W B ∧ D.thin W B ∧
    (W = B ∨ (L B → W ∩ C.points ≠ B ∩ C.points) ∧ (R B → W ∩ D.points ≠ B ∩ D.points))

theorem shrinks {C D : Piece X} (cover : C.points ∪ D.points = Finset.univ)
    {W B} (l : C.thin W B) (r : D.thin W B) : W ⊆ B := by
  intro x hx
  rcases Finset.mem_union.mp (cover.symm ▸ Finset.mem_univ x) with hc | hd
  · exact C.mem_cut.mp (Tables.subset_of_thin C.legal l ((C.mem_cut (x := ⟨x,hc⟩)).mpr hx))
  · exact D.mem_cut.mp (Tables.subset_of_thin D.legal r ((D.mem_cut (x := ⟨x,hd⟩)).mpr hx))

@[instance_reducible] def order (m : J.Marks) : PartialOrder (Finset X) where
  le := Step J.left J.right m.left m.right
  lt W B := Step J.left J.right m.left m.right W B ∧ ¬ Step J.left J.right m.left m.right B W
  le_refl _ := ⟨J.left.tables.order.le_refl _,J.right.tables.order.le_refl _,.inl rfl⟩
  le_antisymm _ _ h k := Finset.Subset.antisymm (shrinks J.cover h.1 h.2.1) (shrinks J.cover k.1 k.2.1)
  le_trans W V B h k := by
    rcases k.2.2 with rfl | both
    · exact h
    have loss (S : Finset X) (ne : V ∩ S ≠ B ∩ S) : W ∩ S ≠ B ∩ S := fun eq =>
      ne (Finset.Subset.antisymm (Finset.inter_subset_inter_right (shrinks J.cover k.1 k.2.1))
        (eq ▸ Finset.inter_subset_inter_right (shrinks J.cover h.1 h.2.1)))
    exact ⟨J.left.tables.order.le_trans _ _ _ h.1 k.1,
      J.right.tables.order.le_trans _ _ _ h.2.1 k.2.1,.inr ⟨loss _ ∘ both.1,loss _ ∘ both.2⟩⟩

theorem order_iff (m : J.Marks) (W B : Finset X) :
    (J.order m).le W B ↔ Step J.left J.right m.left m.right W B := Iff.rfl

theorem subset_of_le {m : J.Marks} {W B : Finset X} (hw : (J.order m).le W B) : W ⊆ B :=
  shrinks J.cover hw.1 hw.2.1

def MinimalOver (m : J.Marks) (B V : Finset X) : Prop :=
  ∀ W, (J.order m).le W B → W ∩ V = B ∩ V → W = B

/-- Complete a requested trace by a minimal lift on the opposite side.
Only a mark on the requested side can prevent this particular completion. -/
private theorem side {C D : Piece X} {L R : Finset X → Prop} {A : Finset X}
    (ha : C.AgreeOn D A) (eq : A = C.points ∩ D.points)
    (cover : C.points ∪ D.points = Finset.univ)
    (enable : ∀ B, R B → ¬ D.minimal B A) (B : Finset X) :
    (∀ S, C.thin S B → ∃ W, Step C D L R W B ∧ W ∩ C.points = S ∩ C.points) ∧
    ((∀ W, Step C D L R W B → W ∩ C.points = B ∩ C.points → W = B) ↔ D.minimal B A ∨ L B) := by
  have eq_of {W} (c : W ∩ C.points = B ∩ C.points) (d : W ∩ D.points = B ∩ D.points) : W = B := by
    have e := congrArg₂ (· ∪ ·) c d
    simpa only [← Finset.inter_union_distrib_left,cover,Finset.inter_univ] using e
  have lift (S) (h : C.thin S B) (ok : L B → S ∩ C.points ≠ B ∩ C.points) :
      ∃ W, Step C D L R W B ∧ W ∩ C.points = S ∩ C.points ∧ D.minimal W A := by
    have hd := (ha.order Finset.inter_subset_right Finset.inter_subset_right).mp (C.trace_thin h ha.left_closed)
    obtain ⟨T,ht,et,mt⟩ := D.lift_minimal ha.right_closed hd
    rw [Finset.inter_eq_left.mpr (Finset.inter_subset_right.trans ha.right_closed.1)] at et
    let W := (S ∩ C.points) ∪ (T ∩ D.points)
    have el : W ∩ C.points = S ∩ C.points := by
      simp only [W, Finset.union_inter_distrib_right,Finset.inter_assoc,Finset.inter_self,
        Finset.inter_comm D.points C.points,← eq,et]
      exact Finset.union_eq_left.mpr (Finset.inter_subset_inter_left ha.left_closed.1)
    have er : W ∩ D.points = T ∩ D.points := by
      simp only [W, Finset.union_inter_distrib_right,Finset.inter_assoc,Finset.inter_self,← eq,← et]
      exact Finset.union_eq_right.mpr (Finset.inter_subset_inter_left ha.right_closed.1)
    have dl := D.cut_eq_iff.mpr er
    have dm : D.minimal W A := by unfold minimal; rwa [dl]
    refine ⟨W,⟨?_,?_,.inr ⟨fun l e => ok l (el.symm.trans e),?_⟩⟩,el,dm⟩
    · unfold Piece.thin; rwa [C.cut_eq_iff.mpr el]
    · unfold Piece.thin; rwa [dl]
    · intro r e
      apply enable _ r
      unfold Piece.minimal at dm ⊢
      rwa [← D.cut_eq_iff.mpr e]
  constructor
  · intro S h
    by_cases e : S ∩ C.points = B ∩ C.points
    · exact ⟨B,⟨C.tables.order.le_refl _,D.tables.order.le_refl _,.inl rfl⟩,e.symm⟩
    obtain ⟨W,w,t,_⟩ := lift S h (fun _ => e)
    exact ⟨W,w,t⟩
  constructor
  · intro m
    apply or_iff_not_imp_right.mpr
    intro off
    obtain ⟨W,w,t,d⟩ := lift B (C.tables.order.le_refl _) (fun l => (off l).elim)
    exact m W w t ▸ d
  · rintro (d|l) W w e
    · apply eq_of e
      apply (D.minimal_iff_ambient ha.right_closed.1).mp d _ w.2.1
      simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr ha.left_closed.1] using congrArg (· ∩ A) e
    · exact w.2.2.resolve_right fun h => h.1 l e

variable (m : J.Marks)

theorem minimal_left (B : Finset X) :
    J.MinimalOver m B J.left.points ↔ J.right.minimal B J.overlap ∨ m.left B :=
  (side (L := m.left) (R := m.right) J.agree rfl J.cover (fun _ r => (m.eligible (.inr r)).2) B).2

theorem lift_left {R B : Finset X} (hr : J.left.thin R B) :
    ∃ W, (J.order m).le W B ∧ W ∩ J.left.points = R ∩ J.left.points :=
  (side (L := m.left) (R := m.right) J.agree rfl J.cover (fun _ r => (m.eligible (.inr r)).2) B).1 R hr

private theorem swap (W B) :
    (J.order m).le W B ↔ Step J.right J.left m.right m.left W B := by
  change Step _ _ _ _ _ _ ↔ _
  unfold Step
  tauto

theorem minimal_right (B : Finset X) :
    J.MinimalOver m B J.right.points ↔ J.left.minimal B J.overlap ∨ m.right B := by
  unfold MinimalOver
  simp only [J.swap m]
  exact (side (L := m.right) (R := m.left) J.agree.symm (Finset.inter_comm ..)
    ((Finset.union_comm ..).trans J.cover) (fun _ l => (m.eligible (.inl l)).1) B).2

theorem lift_right {R B : Finset X} (hr : J.right.thin R B) :
    ∃ W, (J.order m).le W B ∧ W ∩ J.right.points = R ∩ J.right.points := by
  simp only [J.swap m]
  exact (side (L := m.right) (R := m.left) J.agree.symm (Finset.inter_comm ..)
    ((Finset.union_comm ..).trans J.cover) (fun _ l => (m.eligible (.inl l)).1) B).1 R hr

end BinaryJoin
end VCSimpler
