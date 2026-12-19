module

public import VCSimpler.FO.Unsigned
public import Mathlib.Data.Finset.Card

/-! # The extra unit in the unsigned amalgam -/

@[expose] public section

namespace VCSimpler.FO.Unsigned

open Finset

/-- a is the grade on the intersection and c,d are the side grades. -/
def joint (a c d : ℕ) := max c d + if a < min c d then 1 else 0

theorem joint_left {a c d : ℕ} (ac : a ≤ c) (ad : a ≤ d) :
    joint a c d = c ↔ d = a := by
  unfold joint
  split <;> omega

theorem joint_right {a c d : ℕ} (ac : a ≤ c) (ad : a ≤ d) :
    joint a c d = d ↔ c = a := by
  unfold joint
  split <;> omega

theorem joint_bounds {a c d : ℕ} : c ≤ joint a c d ∧ d ≤ joint a c d := by
  unfold joint
  split <;> omega

variable {X : Type*} [DecidableEq X] {P : Finset X → Prop} {g : Finset X → ℕ}
  {B W C D : Finset X}

theorem joint_card (cc : g (B ∩ C) ≤ (B ∩ C).card) (cd : g (B ∩ D) ≤ (B ∩ D).card) :
    joint (g (B ∩ (C ∩ D))) (g (B ∩ C)) (g (B ∩ D)) ≤ B.card := by
  have l : B ∩ C ⊆ B := inter_subset_left
  have r : B ∩ D ⊆ B := inter_subset_left
  unfold joint
  split
  next h =>
    have lc : (B ∩ C).card < B.card := by
      apply card_lt_card
      refine ⟨l,fun sub => ?_⟩
      have eq := Finset.Subset.antisymm l sub
      rw [← inter_assoc,eq] at h
      omega
    have rd : (B ∩ D).card < B.card := by
      apply card_lt_card
      refine ⟨r,fun sub => ?_⟩
      have eq := Finset.Subset.antisymm r sub
      rw [inter_comm C D,← inter_assoc,eq] at h
      omega
    omega
  next =>
    have := card_le_card l
    have := card_le_card r
    omega

/-- The geometry on the union. All tests within a side are induced,
and grades are monotone along nested closed traces. -/
structure Square (P : Finset X → Prop) (g : Finset X → ℕ) (C D : Finset X) : Prop where
  closed : InterClosed P
  left : P C
  right : P D
  proper : ∀ E, P E → E = C ∪ D ∨ E ⊆ C ∨ E ⊆ D
  mono : ∀ B A E, P A → P E → A ⊆ E → g (B ∩ A) ≤ g (B ∩ E)
  grade : ∀ B, B ⊆ C ∪ D →
    g B = joint (g (B ∩ (C ∩ D))) (g (B ∩ C)) (g (B ∩ D))

namespace Square

variable (s : Square P g C D)

include s

theorem flip : Square P g D C := by
  refine ⟨s.closed,s.right,s.left,?_,s.mono,?_⟩
  · intro E e
    rw [union_comm, or_comm (a := E ⊆ D)]
    exact s.proper E e
  · intro B sub
    rw [union_comm] at sub
    rw [s.grade B sub,inter_comm D C]
    simp [joint,max_comm,min_comm]

theorem tie (sub : B ⊆ C ∪ D) :
    g B = g (B ∩ C) ↔ g (B ∩ D) = g (B ∩ (C ∩ D)) := by
  have a := s.closed s.left s.right
  rw [s.grade B sub]
  exact joint_left (s.mono B _ _ a s.left inter_subset_left)
    (s.mono B _ _ a s.right inter_subset_right)

omit s in
private theorem fixed {A E : Finset X} (h : Change P g (B ∩ C) (W ∩ C))
    (a : P A) (e : P E) (ae : A ⊆ E) (ec : E ⊆ C)
    (eq : g (B ∩ A) = g (B ∩ E)) (fix : W ∩ A = B ∩ A) : W ∩ E = B ∩ E := by
  have ca : C ∩ A = A := by rw [inter_comm,inter_eq_left.mpr (ae.trans ec)]
  have ce : C ∩ E = E := by rw [inter_comm,inter_eq_left.mpr ec]
  have H := h.2 a e ae
  simp only [inter_assoc,ca,ce] at H
  exact H eq fix

private theorem whole {A : Finset X} (sub : B ⊆ C ∪ D)
    (l : Change P g (B ∩ C) (W ∩ C)) (r : Change P g (B ∩ D) (W ∩ D))
    (a : P A) (ac : A ⊆ C) (eq : g (B ∩ A) = g B)
    (fix : W ∩ A = B ∩ A) : W ∩ (C ∪ D) = B ∩ (C ∪ D) := by
  have le := s.mono B _ _ a s.left ac
  have bound : g (B ∩ C) ≤ g B := by rw [s.grade B sub]; exact joint_bounds.1
  have tie : g B = g (B ∩ C) := by omega
  have lc := fixed l a s.left ac (Subset.refl _) (eq.trans tie) fix
  have root : W ∩ (C ∩ D) = B ∩ (C ∩ D) := by simp only [← inter_assoc, lc]
  have rd := fixed r (s.closed s.left s.right) s.right inter_subset_right
    (Subset.refl _) ((s.tie sub).mp tie).symm root
  rw [inter_union_distrib_left,inter_union_distrib_left,lc,rd]

theorem change_iff (sub : B ⊆ C ∪ D) (w : W ⊆ B) :
    Change P g B W ↔ Change P g (B ∩ C) (W ∩ C) ∧ Change P g (B ∩ D) (W ∩ D) := by
  refine ⟨fun h => ⟨h.restrict s.closed s.left, h.restrict s.closed s.right⟩, ?_⟩
  rintro ⟨l,r⟩
  refine ⟨w, fun A E a e ae eq fix => ?_⟩
  rcases s.proper E e with rfl | ec | ed
  · rw [inter_eq_left.mpr sub] at eq
    rcases s.proper A a with rfl | ac | ad
    · exact fix
    · exact s.whole sub l r a ac eq fix
    · rw [union_comm] at sub ⊢
      exact s.flip.whole sub r l a ad eq fix
  · exact fixed l a e ae ec eq fix
  · exact fixed r a e ae ed eq fix

/-- A lift in the other side, ending at the grade of the overlap,
makes the grade of the union exactly that of the requested reduction. -/
theorem lift_left (sub : B ⊆ C ∪ D) (h : Lifts P g (B ∩ D) (C ∩ D)) :
    Lifts P g B C := by
  intro R l
  have trace := l.restrict s.closed s.right
  rw [inter_right_comm] at trace
  have req : Change P g (B ∩ D ∩ (C ∩ D)) (R ∩ D) := by
    rw [inter_comm C D, ← inter_assoc, inter_assoc B D D, inter_self]
    exact trace
  obtain ⟨W,r,root,grade⟩ := h req
  rw [inter_comm C D, ← inter_assoc, inter_eq_left.mpr (r.1.trans inter_subset_right)] at root
  have lc : (R ∪ W) ∩ C = R := by
    rw [union_inter_distrib_right, inter_eq_left.mpr (l.1.trans inter_subset_right),
      root, union_eq_left.mpr inter_subset_left]
  have rd : (R ∪ W) ∩ D = W := by
    rw [union_inter_distrib_right, inter_eq_left.mpr (r.1.trans inter_subset_right),
      ← root, union_eq_right.mpr inter_subset_left]
  have w : R ∪ W ⊆ B := union_subset (l.1.trans inter_subset_left) (r.1.trans inter_subset_left)
  refine ⟨R ∪ W, (s.change_iff sub w).mpr (by rw [lc,rd]; exact ⟨l,r⟩),lc,?_⟩
  have eq := s.tie (w.trans sub)
  rw [← inter_assoc, lc, rd] at eq
  exact eq.mpr grade

end Square
end VCSimpler.FO.Unsigned
