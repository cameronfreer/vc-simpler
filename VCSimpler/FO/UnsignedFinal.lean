module

public import VCSimpler.FO.UnsignedJoin

/-! # The exceptional final remainder in unsigned amalgamation

Start with the ordinary square. At the final remainder T omit the extra
unit, so in case (b) the union has the grade of its C trace. This changes
neither side and imposes just one extra test on reductions from T.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned

open Finset

variable {X : Type*} [DecidableEq X] {P : Finset X → Prop} {g : Finset X → ℕ}
  {A B C D E T W : Finset X}

/-- The ordinary amalgam grade with the extra unit suppressed at T. -/
def finalGrade (g : Finset X → ℕ) (C D T B : Finset X) : ℕ :=
  if B = T then max (g (B ∩ C)) (g (B ∩ D)) else g B

theorem finalGrade_at (high : g (T ∩ D) < g (T ∩ C)) :
    finalGrade g C D T T = g (T ∩ C) := by
  simp [finalGrade, max_eq_left high.le]

namespace Square

variable (s : Square P g C D)

include s

theorem final_grade (T : Finset X) (sub : B ⊆ C ∪ D) :
    finalGrade g C D T B = max (g (B ∩ C)) (g (B ∩ D)) +
      if B ≠ T ∧ g (B ∩ (C ∩ D)) < min (g (B ∩ C)) (g (B ∩ D)) then 1 else 0 := by
  by_cases e : B = T
  · simp [finalGrade, e]
  · simp [finalGrade, e, s.grade B sub, joint]

theorem final_bounds (T : Finset X) (sub : B ⊆ C ∪ D) :
    max (g (B ∩ C)) (g (B ∩ D)) ≤ finalGrade g C D T B ∧
      finalGrade g C D T B ≤ g B := by
  have bound : max (g (B ∩ C)) (g (B ∩ D)) ≤ g B := by
    rw [s.grade B sub]
    exact Nat.le_add_right _ _
  unfold finalGrade
  split
  · exact ⟨le_rfl, bound⟩
  · exact ⟨bound, le_rfl⟩

theorem final_card (T : Finset X) (sub : B ⊆ C ∪ D)
    (cc : g (B ∩ C) ≤ (B ∩ C).card) (cd : g (B ∩ D) ≤ (B ∩ D).card) :
    finalGrade g C D T B ≤ B.card :=
  (s.final_bounds T sub).2.trans ((s.grade B sub).trans_le (joint_card cc cd))

/-- In particular an ordinary lift with the grade of its requested trace
keeps that grade, even when its endpoint is T. -/
theorem final_eq_of_tie (T : Finset X) (sub : B ⊆ C ∪ D)
    (tie : g B = g (B ∩ C) ∨ g B = g (B ∩ D)) : finalGrade g C D T B = g B := by
  have := s.final_bounds T sub
  omega

theorem final_eq_on_side (T : Finset X) (side : B ⊆ C ∨ B ⊆ D) :
    finalGrade g C D T B = g B := by
  rcases side with l | r
  · exact s.final_eq_of_tie T (l.trans subset_union_left) (.inl (by rw [inter_eq_left.mpr l]))
  · exact s.final_eq_of_tie T (r.trans subset_union_right) (.inr (by rw [inter_eq_left.mpr r]))

/-- The exceptional grade still dominates every smaller closed trace. -/
theorem final_mono (T B : Finset X) (a : P A) (e : P E) (ae : A ⊆ E) :
    finalGrade g C D T (B ∩ A) ≤ finalGrade g C D T (B ∩ E) := by
  have cover : E ⊆ C ∪ D := by
    rcases s.proper E e with rfl | l | r
    · exact Subset.refl _
    · exact l.trans subset_union_left
    · exact r.trans subset_union_right
  have low := (s.final_bounds T (B := B ∩ A) (inter_subset_right.trans (ae.trans cover))).2
  have up := (s.final_bounds T (B := B ∩ E) (inter_subset_right.trans cover)).1
  have via (K : Finset X) (k : P K) (ak : A ⊆ K) : g (B ∩ A) ≤ g (B ∩ E ∩ K) := by
    have m := s.mono (B ∩ E) A K a k ak
    rwa [inter_assoc, inter_eq_right.mpr ae] at m
  rcases s.proper A a with rfl | l | r
  · rw [Finset.Subset.antisymm ae cover]
  · exact low.trans ((via C s.left l).trans ((le_max_left ..).trans up))
  · exact low.trans ((via D s.right r).trans ((le_max_right ..).trans up))

theorem final_change_on_side (T : Finset X) (side : B ⊆ C ∨ B ⊆ D) :
    Change P (finalGrade g C D T) B W ↔ Change P g B W := by
  have eq (K : Finset X) : finalGrade g C D T (B ∩ K) = g (B ∩ K) :=
    s.final_eq_on_side T (side.imp (inter_subset_left.trans ·) (inter_subset_left.trans ·))
  simp only [Change, eq]

/-- The overlap has strictly smaller final grade than the C trace in case (b). -/
theorem final_overlap_lt (high : g (T ∩ D) < g (T ∩ C)) :
    g (T ∩ (C ∩ D)) < g (T ∩ C) :=
  (s.mono T _ _ (s.closed s.left s.right) s.right inter_subset_right).trans_lt high

private theorem final_traces (h : Change P (finalGrade g C D T) B W) :
    Change P g (B ∩ C) (W ∩ C) ∧ Change P g (B ∩ D) (W ∩ D) := by
  exact ⟨(s.final_change_on_side T (.inl inter_subset_right)).mp (h.restrict s.closed s.left),
    (s.final_change_on_side T (.inr inter_subset_right)).mp (h.restrict s.closed s.right)⟩

/-- The only new implication is the test from C to the whole at T. -/
private theorem final_of_change (sub : B ⊆ C ∪ D)
    (high : B = T → g (T ∩ D) < g (T ∩ C))
    (h : Change P g B W) (keep : B = T → W ∩ C = B ∩ C → W = B) :
    Change P (finalGrade g C D T) B W := by
  refine ⟨h.1, fun A E a e ae eq fix => ?_⟩
  rcases s.proper E e with rfl | side
  · rcases s.proper A a with rfl | small
    · exact fix
    have tr : B ∩ A ⊆ C ∨ B ∩ A ⊆ D :=
      small.imp (inter_subset_right.trans ·) (inter_subset_right.trans ·)
    rw [s.final_eq_on_side T tr, inter_eq_left.mpr sub] at eq
    by_cases bt : B = T
    · have gt := high bt
      subst B
      rw [finalGrade_at gt] at eq
      rcases small with ac | ad
      · have lc := h.2 a s.left ac eq fix
        rw [keep rfl lc]
      · exact (gt.not_ge (eq.symm.trans_le (s.mono T _ _ a s.right ad))).elim
    · rw [finalGrade, ite_eq_right bt] at eq
      exact h.2 a e ae (by rw [inter_eq_left.mpr sub, eq]) fix
  · have tr : B ∩ E ⊆ C ∨ B ∩ E ⊆ D :=
      side.imp (inter_subset_right.trans ·) (inter_subset_right.trans ·)
    have sub' : B ∩ A ⊆ B ∩ E := inter_subset_inter_left ae
    rw [s.final_eq_on_side T (tr.imp (sub'.trans ·) (sub'.trans ·)),
      s.final_eq_on_side T tr] at eq
    exact h.2 a e ae eq fix

/-- The new reductions are exactly the ordinary ones that cannot keep the
left trace fixed while shrinking the final remainder. -/
theorem final_change_iff (whole : P (C ∪ D)) (sub : B ⊆ C ∪ D)
    (high : g (T ∩ D) < g (T ∩ C)) :
    Change P (finalGrade g C D T) B W ↔
      Change P g B W ∧ (B = T → W ∩ C = B ∩ C → W = B) := by
  refine ⟨fun h => ⟨?_, ?_⟩,
    fun ⟨h, keep⟩ => s.final_of_change sub (fun _ => high) h keep⟩
  · exact (s.change_iff sub h.1).mpr (s.final_traces h)
  · rintro rfl fix
    apply h.rigid s.left whole subset_union_left sub _ fix
    rw [s.final_eq_on_side B (.inl inter_subset_right), finalGrade_at high]

/-- Away from the remainder the usual two side tests suffice. -/
theorem change_away_final_iff (sub : B ⊆ C ∪ D) (w : W ⊆ B) (ne : B ≠ T) :
    Change P (finalGrade g C D T) B W ↔
      Change P g (B ∩ C) (W ∩ C) ∧ Change P g (B ∩ D) (W ∩ D) :=
  ⟨s.final_traces, fun h => s.final_of_change sub (fun e => (ne e).elim)
    ((s.change_iff sub w).mpr h) (fun e => (ne e).elim)⟩

/-- At T in case (b) a strict reduction must also shrink the C trace. -/
theorem change_at_final_iff (whole : P (C ∪ D)) (sub : T ⊆ C ∪ D) (w : W ⊆ T)
    (high : g (T ∩ D) < g (T ∩ C)) :
    Change P (finalGrade g C D T) T W ↔
      Change P g (T ∩ C) (W ∩ C) ∧ Change P g (T ∩ D) (W ∩ D) ∧
      (W ≠ T → W ∩ C ⊂ T ∩ C) := by
  rw [s.final_change_iff whole sub high, s.change_iff sub w]
  constructor
  · rintro ⟨⟨l, r⟩, keep⟩
    exact ⟨l, r, fun ne => Finset.ssubset_iff_subset_ne.mpr
      ⟨l.1, fun e => ne (keep rfl e)⟩⟩
  · rintro ⟨l, r, shrink⟩
    exact ⟨⟨l, r⟩, fun _ fix => Classical.byContradiction fun ne =>
      (Finset.ssubset_iff_subset_ne.mp (shrink ne)).2 fix⟩

/-- The left side also ties at T, regardless of the overlap grade. -/
theorem final_tie_left (sub : B ⊆ C ∪ D) (high : g (T ∩ D) < g (T ∩ C)) :
    finalGrade g C D T B = g (B ∩ C) ↔
      B = T ∨ g (B ∩ D) = g (B ∩ (C ∩ D)) := by
  by_cases bt : B = T
  · subst B
    exact iff_of_true (finalGrade_at high) (.inl rfl)
  · rw [finalGrade, ite_eq_right bt, s.tie sub, or_iff_right bt]

/-- The right tie still characterizes equality of the left and overlap grades.
At T both equalities are impossible. -/
theorem final_tie_right (sub : B ⊆ C ∪ D) (high : g (T ∩ D) < g (T ∩ C)) :
    finalGrade g C D T B = g (B ∩ D) ↔ g (B ∩ C) = g (B ∩ (C ∩ D)) := by
  by_cases bt : B = T
  · subst B
    rw [finalGrade_at high]
    exact iff_of_false high.ne' (s.final_overlap_lt high).ne'
  · rw [finalGrade, ite_eq_right bt, inter_comm C D]
    exact s.flip.tie (by rw [union_comm]; exact sub)

/-- A lift from the right with the requested endpoint grade necessarily
shrinks the C trace at T. Otherwise it would give H = H_A. -/
theorem final_right_shrinks (sub : T ⊆ C ∪ D) (w : W ⊆ T)
    (high : g (T ∩ D) < g (T ∩ C)) (tie : finalGrade g C D T W = g (W ∩ D)) :
    W ∩ C ⊂ T ∩ C := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_inter_right w, ?_⟩
  intro fix
  have root := (s.final_tie_right (w.trans sub) high).mp tie
  rw [← inter_assoc, fix, inter_assoc] at root
  exact (s.final_overlap_lt high).ne' root

/-- Lift from C by lifting the overlap in D. For the unchanged C trace at T,
use the identity on T itself. -/
theorem final_lift_left (sub : B ⊆ C ∪ D) (high : g (T ∩ D) < g (T ∩ C))
    (h : Lifts P g (B ∩ D) (C ∩ D)) : Lifts P (finalGrade g C D T) B C := by
  intro R l
  have endR := s.final_eq_on_side T (.inl (l.1.trans inter_subset_right))
  by_cases same : B = T ∧ R = B ∩ C
  · refine ⟨B, Change.refl _, same.2.symm, ?_⟩
    rw [endR, same.2, same.1, finalGrade_at high]
  have req := (s.final_change_on_side T (.inl inter_subset_right)).mp l
  obtain ⟨W, move, tr, grade⟩ := s.lift_left sub h req
  have tie : g W = g (W ∩ C) := by rw [tr, grade]
  refine ⟨W, s.final_of_change sub (fun _ => high) move ?_, tr, ?_⟩
  · exact fun bt fix => (same ⟨bt, tr.symm.trans fix⟩).elim
  · rw [s.final_eq_of_tie T (move.1.trans sub) (.inl tie), endR, grade]

/-- Lift from D by lifting the overlap in C. The resulting endpoint has the
grade of its D trace and therefore passes the extra reduction test at T. -/
theorem final_lift_right (sub : B ⊆ C ∪ D) (high : g (T ∩ D) < g (T ∩ C))
    (h : Lifts P g (B ∩ C) (C ∩ D)) : Lifts P (finalGrade g C D T) B D := by
  intro R r
  have req := (s.final_change_on_side T (.inr inter_subset_right)).mp r
  have sub' : B ⊆ D ∪ C := by rw [union_comm]; exact sub
  rw [inter_comm C D] at h
  obtain ⟨W, move, tr, grade⟩ := s.flip.lift_left sub' h req
  have tie : g W = g (W ∩ D) := by rw [tr, grade]
  have endpoint := s.final_eq_of_tie T (move.1.trans sub) (.inr tie)
  refine ⟨W, s.final_of_change sub (fun _ => high) move ?_, tr, ?_⟩
  · intro bt fix
    subst B
    have shrink := s.final_right_shrinks sub move.1 high (endpoint.trans tie)
    exact ((Finset.ssubset_iff_subset_ne.mp shrink).2 fix).elim
  · rw [endpoint, s.final_eq_on_side T (.inr (r.1.trans inter_subset_right)), grade]

/-- A lifting law internal to either side is inherited without changing
the requested trace or the endpoint grade. -/
theorem final_lifts_on_side (T : Finset X) (side : B ⊆ C ∨ B ⊆ D)
    (h : Lifts P g B A) : Lifts P (finalGrade g C D T) B A := by
  intro R req
  have inside {Z : Finset X} (z : Z ⊆ B) : Z ⊆ C ∨ Z ⊆ D :=
    side.imp (z.trans ·) (z.trans ·)
  have small := inside (show B ∩ A ⊆ B from inter_subset_left)
  obtain ⟨W, move, tr, grade⟩ := h ((s.final_change_on_side T small).mp req)
  refine ⟨W, (s.final_change_on_side T side).mpr move, tr, ?_⟩
  rw [s.final_eq_on_side T (inside move.1),
    s.final_eq_on_side T (inside (req.1.trans inter_subset_left)), grade]

/-- Clause (ii) for every closed test in the amalgam, given clause (ii)
inside each of the two original sides. -/
theorem final_lifts (sub : B ⊆ C ∪ D) (high : g (T ∩ D) < g (T ∩ C))
    (left : ∀ K, P K → K ⊆ C → Lifts P g (B ∩ C) K)
    (right : ∀ K, P K → K ⊆ D → Lifts P g (B ∩ D) K)
    (a : P A) : Lifts P (finalGrade g C D T) B A := by
  have root := s.closed s.left s.right
  rcases s.proper A a with rfl | ac | ad
  · exact Lifts.whole sub
  · have outer := s.final_lift_left sub high (right _ root inter_subset_right)
    exact outer.trans (s.final_lifts_on_side T (.inl inter_subset_right) (left _ a ac)) ac
  · have outer := s.final_lift_right sub high (left _ root inter_subset_left)
    exact outer.trans (s.final_lifts_on_side T (.inr inter_subset_right) (right _ a ad)) ad

end Square
end VCSimpler.FO.Unsigned
