module

public import VCSimpler.FO.UnsignedFinal

/-! # Equal terminal grades in an unsigned square

Both sides attain the new grade at the distinguished mask. A proper
reduction there must move both sides. This includes the case where
the overlap already has full grade.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.EqualTerminal

open Finset

variable {X : Type*} [DecidableEq X] {P : Finset X → Prop} {g : Finset X → ℕ}
  {A B C D T W : Finset X}

theorem grade_at (eq : g (T ∩ C) = g (T ∩ D)) :
    finalGrade g C D T T = g (T ∩ C) := by
  simp [finalGrade, eq]

variable (s : Square P g C D) (eq : g (T ∩ C) = g (T ∩ D))

include s eq

/-- The two extra tests apply only to a reduction starting at the terminal mask. -/
theorem change_iff (whole : P (C ∪ D)) (sub : B ⊆ C ∪ D) :
    Change P (finalGrade g C D T) B W ↔ Change P g B W ∧
      (B = T → W ∩ C = B ∩ C ∨ W ∩ D = B ∩ D → W = B) := by
  constructor
  · intro h
    refine ⟨(s.change_iff sub h.1).mpr ⟨?_, ?_⟩, ?_⟩
    · exact (s.final_change_on_side T (.inl inter_subset_right)).mp (h.restrict s.closed s.left)
    · exact (s.final_change_on_side T (.inr inter_subset_right)).mp (h.restrict s.closed s.right)
    · rintro rfl (fix | fix)
      · apply h.rigid s.left whole subset_union_left sub _ fix
        rw [s.final_eq_on_side _ (.inl inter_subset_right), grade_at eq]
      · apply h.rigid s.right whole subset_union_right sub _ fix
        rw [s.final_eq_on_side _ (.inr inter_subset_right), grade_at eq, eq]
  · rintro ⟨h, keep⟩
    by_cases same : B = T
    · subst B
      refine ⟨h.1, fun A E a e ae tie fix => ?_⟩
      rcases s.proper E e with rfl | side
      · rcases s.proper A a with rfl | small
        · exact fix
        rw [s.final_eq_on_side T (small.imp (inter_subset_right.trans ·)
          (inter_subset_right.trans ·)), inter_eq_left.mpr sub, grade_at eq] at tie
        apply congrArg (· ∩ (C ∪ D)) (keep rfl ?_)
        rcases small with ac | ad
        · exact .inl (h.2 a s.left ac tie fix)
        · exact .inr (h.2 a s.right ad (tie.trans eq) fix)
      · have tr : T ∩ E ⊆ C ∨ T ∩ E ⊆ D :=
          side.imp (inter_subset_right.trans ·) (inter_subset_right.trans ·)
        have le : T ∩ A ⊆ T ∩ E := inter_subset_inter_left ae
        rw [s.final_eq_on_side T (tr.imp (le.trans ·) (le.trans ·)),
          s.final_eq_on_side T tr] at tie
        exact h.2 a e ae tie fix
    · exact (s.change_away_final_iff sub h.1 same).mpr ((s.change_iff sub h.1).mp h)

/-- An ordinary lift of a strict request cannot keep the opposite side.
Indeed, the endpoint tie would make that side tie with the root already
at the source. Both sides would then have full ordinary grade. -/
theorem lift_left (whole : P (C ∪ D)) (sub : B ⊆ C ∪ D)
    (lift : Lifts P g B C) : Lifts P (finalGrade g C D T) B C := by
  intro R req
  have endR := s.final_eq_on_side T (.inl (req.1.trans inter_subset_right))
  by_cases same : B = T ∧ R = B ∩ C
  · refine ⟨B, Change.refl _, same.2.symm, ?_⟩
    rw [endR, same.2, same.1, grade_at eq]
  obtain ⟨W,move,tr,gr⟩ := lift ((s.final_change_on_side T (.inl inter_subset_right)).mp req)
  have tie : g W = g (W ∩ C) := gr.trans (congrArg g tr.symm)
  refine ⟨W, (change_iff s eq whole sub).mpr ⟨move, ?_⟩, tr, ?_⟩
  · rintro bt (fix | fix)
    · exact (same ⟨bt, tr.symm.trans fix⟩).elim
    · subst B
      have root := (s.tie (move.1.trans sub)).mp tie
      rw [inter_comm C D, ← inter_assoc, fix, inter_assoc, inter_comm D C] at root
      have full := (s.tie sub).mpr root
      exact move.rigid s.right whole subset_union_right sub (eq.symm.trans full.symm) fix
  · rw [s.final_eq_of_tie T (move.1.trans sub) (.inl tie), endR, gr]

/-- Clause (ii) survives the final grade change on every closed trace. -/
theorem lifts (whole : P (C ∪ D)) (sub : B ⊆ C ∪ D)
    (old : ∀ U E, P E → Lifts P g U E) (a : P A) :
    Lifts P (finalGrade g C D T) B A := by
  rcases s.proper A a with rfl | ac | ad
  · exact Lifts.whole sub
  · have outer := lift_left s eq whole sub (old _ _ s.left)
    exact outer.trans (s.final_lifts_on_side T (.inl inter_subset_right) (old _ _ a)) ac
  · have outer := lift_left s.flip eq.symm (by rw [union_comm]; exact whole)
      (by rw [union_comm]; exact sub) (old B _ s.right)
    have swap : finalGrade g D C T = finalGrade g C D T := by
      funext U
      simp only [finalGrade, max_comm]
    rw [swap] at outer
    exact outer.trans (s.final_lifts_on_side T (.inr inter_subset_right) (old _ _ a)) ad

end VCSimpler.FO.Unsigned.EqualTerminal
