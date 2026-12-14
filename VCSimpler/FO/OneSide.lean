module

public import Mathlib.Data.Fintype.Powerset

/-! The order in the one-sided product, independent of rows and grades. -/

@[expose] public section

namespace VCSimpler.FO.OneSide

open Finset

abbrev Included {X : Type} (W B : Finset X) := W ⊆ B

structure Thinning (X : Type) where
  order : PartialOrder (Finset X)
  sub {W B} : order.le W B → Included W B
  empty (B) : order.le ∅ B

variable {X : Type} [DecidableEq X]

/-- Law (i) at B, in both directions. -/
def Trace (p q : Thinning X) (S B : Finset X) :=
  ∀ R, q.order.le R (B ∩ S) ↔ ∃ W, p.order.le W B ∧ W ∩ S = R

def MinimalOver (p : Thinning X) (B S : Finset X) :=
  ∀ W, p.order.le W B → W ∩ S = B ∩ S → W = B

variable [Fintype X] {C D : Finset X}

structure Span (C D : Finset X) where
  cover : C ∪ D = univ
  c : Thinning X
  d : Thinning X
  root : Thinning X
  left (B) : Trace c root D (B ∩ C)
  right (B) : Trace d root C (B ∩ D)

variable (s : Span C D) (protect : Prop) (T : Finset X)

/-- Only strict comparisons into the final mask T can be deleted. -/
def Step (W B : Finset X) :=
  s.c.order.le (W ∩ C) (B ∩ C) ∧ s.d.order.le (W ∩ D) (B ∩ D) ∧
    (protect → B = T → W ∩ C = B ∩ C → W = B)

theorem subset {W B} (h : Step s protect T W B) : W ⊆ B := by
  have e : W ∩ C ∪ W ∩ D = W := by rw [← inter_union_distrib_left, s.cover, inter_univ]
  exact e ▸ union_subset ((s.c.sub h.1).trans inter_subset_left)
    ((s.d.sub h.2.1).trans inter_subset_left)

@[instance_reducible] def order : PartialOrder (Finset X) where
  le := Step s protect T
  lt W B := Step s protect T W B ∧ ¬ Step s protect T B W
  le_refl _ := ⟨s.c.order.le_refl _, s.d.order.le_refl _, fun _ _ _ => rfl⟩
  le_antisymm _ _ h k := Finset.Subset.antisymm (subset s protect T h) (subset s protect T k)
  le_trans W V B h k := by
    refine ⟨s.c.order.le_trans _ _ _ h.1 k.1, s.d.order.le_trans _ _ _ h.2.1 k.2.1, ?_⟩
    intro on top eq
    have mid := k.2.2 on top (Finset.Subset.antisymm (s.c.sub k.1) (eq ▸ s.c.sub h.1))
    subst V
    exact h.2.2 on top eq

variable (eligible : protect → ¬ MinimalOver s.c (T ∩ C) D)

include eligible in
private theorem strict (on : protect) :
    ∃ P, s.c.order.le P (T ∩ C) ∧ P ∩ D = T ∩ C ∩ D ∧ P ≠ T ∩ C := by
  by_contra h
  exact eligible on fun P hp e => Classical.byContradiction fun ne => h ⟨P, hp, e, ne⟩

def product : Thinning X where
  order := order s protect T
  sub := subset s protect T
  empty B := by
    refine ⟨by simpa using s.c.empty (B ∩ C), by simpa using s.d.empty (B ∩ D), ?_⟩
    rintro on rfl eq
    obtain ⟨P, hp, _, ne⟩ := strict s protect B eligible on
    rw [empty_inter] at eq
    exact (ne (Finset.Subset.antisymm (s.c.sub hp) (eq ▸ empty_subset P))).elim

private theorem glue {B P Q} (hp : s.c.order.le P (B ∩ C)) (hq : s.d.order.le Q (B ∩ D))
    (same : P ∩ D = Q ∩ C) (loss : protect → B = T → P ≠ B ∩ C) :
    ∃ W, (product s protect T eligible).order.le W B ∧ W ∩ C = P ∧ W ∩ D = Q := by
  have l : (P ∪ Q) ∩ C = P := by
    rw [union_inter_distrib_right, inter_eq_left.mpr ((s.c.sub hp).trans inter_subset_right),
      ← same, union_eq_left.mpr inter_subset_left]
  have r : (P ∪ Q) ∩ D = Q := by
    rw [union_inter_distrib_right, inter_eq_left.mpr ((s.d.sub hq).trans inter_subset_right),
      same, union_eq_right.mpr inter_subset_left]
  refine ⟨_, ?_, l, r⟩
  change Step s protect T _ _
  rw [Step, l, r]
  exact ⟨hp, hq, fun on e h => (loss on e h).elim⟩

theorem trace_C (B) : Trace (product s protect T eligible) s.c C B := by
  intro P
  refine ⟨fun hp => ?_, fun ⟨_, h, e⟩ => e ▸ h.1⟩
  by_cases eq : P = B ∩ C
  · exact ⟨B, (order s protect T).le_refl _, eq.symm⟩
  have a := (s.left B _).mpr ⟨P, hp, rfl⟩
  rw [inter_right_comm B] at a
  obtain ⟨Q, hq, e⟩ := (s.right B _).mp a
  obtain ⟨W, h, l, _⟩ := glue s protect T eligible hp hq e.symm (fun _ _ => eq)
  exact ⟨W, h, l⟩

/-- When D keeps the overlap, use an actual strict thinning on C. -/
private theorem complete_D {B Q} (hq : s.d.order.le Q (B ∩ D)) :
    ∃ W, (product s protect T eligible).order.le W B ∧ W ∩ D = Q ∧
      (protect → B = T → W ∩ C ≠ B ∩ C) := by
  have a := (s.right B _).mpr ⟨Q, hq, rfl⟩
  rw [inter_right_comm B] at a
  obtain ⟨P, hp, same⟩ := (s.left B _).mp a
  have choose : ∃ R, s.c.order.le R (B ∩ C) ∧ R ∩ D = Q ∩ C ∧
      (protect → B = T → R ≠ B ∩ C) := by
    by_cases h : protect ∧ B = T ∧ P = B ∩ C
    · obtain ⟨on, rfl, rfl⟩ := h
      obtain ⟨R, hr, e, ne⟩ := strict s protect B eligible on
      exact ⟨R, hr, e.trans same, fun _ _ => ne⟩
    exact ⟨P, hp, same, fun on top eq => h ⟨on, top, eq⟩⟩
  obtain ⟨R, hr, e, loss⟩ := choose
  obtain ⟨W, hw, l, r⟩ := glue s protect T eligible hr hq e loss
  exact ⟨W, hw, r, by rw [l]; exact loss⟩

theorem trace_D (B) : Trace (product s protect T eligible) s.d D B := by
  intro Q
  refine ⟨fun hq => ?_, fun ⟨_, h, e⟩ => e ▸ h.2.1⟩
  obtain ⟨W, h, r, _⟩ := complete_D s protect T eligible hq
  exact ⟨W, h, r⟩

/-- In the ordinary product the opposite side decides minimality. -/
theorem minimal_C (B) :
    MinimalOver (product s protect T eligible) B C ↔
      MinimalOver s.d (B ∩ D) C ∨ (protect ∧ B = T) := by
  constructor
  · intro m
    by_cases on : protect ∧ B = T
    · exact .inr on
    left
    intro Q hq same
    rw [inter_right_comm B] at same
    obtain ⟨W, h, l, r⟩ := glue s protect T eligible (s.c.order.le_refl _) hq same.symm
      (fun p e => (on ⟨p, e⟩).elim)
    rw [← r, m W h l]
  rintro (m | ⟨on, top⟩) W h l
  · have r := m _ h.2.1 (by rw [inter_right_comm W, l, inter_right_comm B])
    simpa only [← inter_union_distrib_left, s.cover, inter_univ] using congrArg₂ (· ∪ ·) l r
  exact h.2.2 on top l

theorem protected_top (on : protect) :
    MinimalOver (product s protect T eligible) T C ∧
    ¬ MinimalOver (product s protect T eligible) T D := by
  refine ⟨fun _ h => h.2.2 on rfl, fun m => ?_⟩
  obtain ⟨W, h, r, loss⟩ := complete_D s protect T eligible (B := T) (s.d.order.le_refl _)
  exact loss on rfl (congrArg (· ∩ C) (m W h r))

end VCSimpler.FO.OneSide
