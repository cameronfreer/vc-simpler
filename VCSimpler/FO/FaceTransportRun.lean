module

public import VCSimpler.FO.FaceTransportGrade
public import VCSimpler.FO.FaceTransportPlan

/-! # Transport of least lifts and recorded schedules
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceTransport
open Finset UnsignedCode SupportGrade SupportRow
open scoped Classical
noncomputable section


variable {X Y J K : Type} [DecidableEq X] [DecidableEq Y] {f : X ↪ Y}
  {A B C U V F : Finset X} {r s : Seq X}
  {P : Finset X → Prop} {Q : Finset Y → Prop} {g : Finset X → ℕ} {h : Finset Y → ℕ}
  {v : Finset X → Seq X} {w : Finset Y → Seq Y}

def push (f : X ↪ Y) (r : Seq X) : Seq Y := fun t => (r t).map f

omit [DecidableEq X] [DecidableEq Y] in
@[simp] theorem push_apply (t : ℕ) : push f r t = (r t).map f := rfl

theorem push_restrict (f : X ↪ Y) (A : Finset X) (r : Seq X) :
    push f (restrictTo A r) = restrictTo (A.map f) (push f r) := by
  funext t; exact map_inter _ _

omit [DecidableEq X] [DecidableEq Y] in
theorem push_clip (f : X ↪ Y) (k : ℕ) (r : Seq X) :
    push f (clip k r) = clip k (push f r) := by
  funext t; by_cases le : t ≤ k <;> simp [push,clip,le]

theorem map_least (move : ∀ W, Change P g U W ↔ Change Q h (U.map f) (W.map f)) :
    (least P g A U V).map f = least Q h (A.map f) (U.map f) (V.map f) := by
  unfold least
  rw [filter_map]
  apply congrArg (Finset.map f)
  refine filter_congr fun x _ => ⟨?_,?_⟩
  · intro test T c tr
    obtain ⟨W,_,rfl⟩ := subset_map_iff.mp c.1
    rw [← map_inter] at tr
    exact (mem_map' f).mpr (test W ((move W).mpr c) (map_injective f tr))
  · intro test W c tr
    exact (mem_map' f).mp (test _ ((move W).mp c) (by rw [← map_inter,tr]))

theorem map_next (move : ∀ W, Change P g U W ↔ Change Q h (U.map f) (W.map f)) :
    (nextMask P g A U V F).map f =
      nextMask Q h (A.map f) (U.map f) (V.map f) (F.map f) := by
  simp only [nextMask,← map_inter,(map_injective f).eq_iff,map_eq_empty,← move]
  split
  · rfl
  split
  · exact map_empty _
  split
  · rfl
  exact map_least move

theorem next_sub : nextMask P g A U V F ⊆ U := by
  unfold nextMask
  split
  next ok => exact ok.1.1
  split
  · exact empty_subset _
  split
  · exact Subset.refl _
  exact filter_subset _ _

theorem push_run (grade : g B = h (B.map f)) (cuts : push f (v B) = w (B.map f))
    (sub : ∀ t, v B t ⊆ B)
    (move : ∀ U ⊆ B, ∀ W, Change P g U W ↔ Change Q h (U.map f) (W.map f))
    (A : Finset X) (u r : Seq X) :
    push f (run P g v B A u r) = run Q h w (B.map f) (A.map f) (push f u) (push f r) := by
  have low (t) (ht : t ≤ g B) :
      run P g v B A u r t ⊆ B ∧
      (run P g v B A u r t).map f = run Q h w (B.map f) (A.map f) (push f u) (push f r) t := by
    rw [run_low ht,run_low (ht.trans grade.le),← grade,← cuts]
    simp only [push_apply,← map_inter,(map_injective f).eq_iff]
    split
    · exact ⟨Subset.refl _,rfl⟩
    exact ⟨sub t,rfl⟩
  suffices all : ∀ t, run P g v B A u r t ⊆ B ∧
      (run P g v B A u r t).map f = run Q h w (B.map f) (A.map f) (push f u) (push f r) t from
    funext fun t => (all t).2
  intro t
  induction t with
  | zero => exact low 0 (Nat.zero_le _)
  | succ t ih =>
    by_cases le : t+1 ≤ g B
    · exact low _ le
    rw [run,ite_eq_right le]
    conv =>
      rhs; rhs
      rw [run,ite_eq_right (by rwa [← grade] : ¬ t+1 ≤ h (B.map f)),← ih.2]
    exact ⟨next_sub.trans ih.1,map_next (move _ ih.1)⟩

variable {L : Records X J} {M : Records Y K}

/-- Only rounds with an actual loss matter. The index types need not
agree, nor must they carry orders. -/
structure Rounds (L : Records X J) (M : Records Y K) (C : Finset X) (f : X ↪ Y) : Prop where
  forth : ∀ z, (∃ t, L.cut z t ∩ C ≠ L.mask z ∩ C) →
    ∃ y, (L.mask z ∩ C).map f = M.mask y ∩ C.map f ∧
      push f (restrictTo C (L.cut z)) = restrictTo (C.map f) (M.cut y)
  back : ∀ y, (∃ t, M.cut y t ∩ C.map f ≠ M.mask y ∩ C.map f) →
    ∃ z, (L.mask z ∩ C).map f = M.mask y ∩ C.map f ∧
      push f (restrictTo C (L.cut z)) = restrictTo (C.map f) (M.cut y)

theorem Rounds.sub (a : Rounds L M C f) (ac : A ⊆ C) : Rounds L M A f := by
  have small := map_subset_map (f := f) |>.mpr ac
  have trim {z y} (m : (L.mask z ∩ C).map f = M.mask y ∩ C.map f)
      (u : push f (restrictTo C (L.cut z)) = restrictTo (C.map f) (M.cut y)) :
      (L.mask z ∩ A).map f = M.mask y ∩ A.map f ∧
      push f (restrictTo A (L.cut z)) = restrictTo (A.map f) (M.cut y) := by
    constructor
    · rw [← inter_small (B := L.mask z) ac,map_inter,m,inter_small small]
    rw [← restrict_twice ac,push_restrict,u,restrict_twice small]
  constructor
  · rintro z ⟨t,d⟩
    obtain ⟨y,m,u⟩ := a.forth z ⟨t,fun eq => d (by
      rw [← inter_small (B := L.cut z t) ac,eq,inter_small ac])⟩
    exact ⟨y,trim m u⟩
  · rintro y ⟨t,d⟩
    obtain ⟨z,m,u⟩ := a.back y ⟨t,fun eq => d (by
      rw [← inter_small (B := M.cut y t) small,eq,inter_small small])⟩
    exact ⟨z,trim m u⟩

theorem Rounds.guide (a : Rounds L M C f) (B : Finset X) :
    push f (L.guide C B) = M.guide (C.map f) (B.map f) := by
  by_cases ex : ∃ z, L.Occupies C B z
  · obtain ⟨z,m,t,d⟩ := ex
    obtain ⟨y,e,u⟩ := a.forth z ⟨t,by rwa [m]⟩
    rw [m] at e
    have occ : M.Occupies (C.map f) (B.map f) y := by
      refine ⟨e.symm,t,?_⟩
      change restrictTo _ _ t ≠ _
      rw [← u,push_apply,restrict_apply]
      exact (map_injective f).ne d
    rw [Records.guide_eq ⟨m,t,d⟩,Records.guide_eq occ,u]
  have no : ¬ ∃ y, M.Occupies (C.map f) (B.map f) y := by
    rintro ⟨y,m,t,d⟩
    obtain ⟨z,e,u⟩ := a.back y ⟨t,by rwa [m]⟩
    refine ex ⟨z,map_injective f (e.trans m),t,fun eq => d ?_⟩
    exact (congrFun u t).symm.trans (congrArg (Finset.map f) eq)
  rw [Records.guide,Records.guide,dite_eq_right ex,dite_eq_right no]
  rfl

theorem early_iff {ι : Type} [DecidableEq ι] {D : Diagram ι X} {I : Finset ι} :
    (∃ z, Early D L I B z) ↔ L.guide (D.carrier I) B (D.grade I B) ≠ B := by
  constructor
  · rintro ⟨z,m,d⟩
    rw [Records.guide_eq (show L.Occupies (D.carrier I) B z from ⟨m,D.grade I B,d⟩)]
    exact d
  intro ne
  by_cases ex : ∃ z, L.Occupies (D.carrier I) B z
  · obtain ⟨z,occ⟩ := ex
    rw [Records.guide_eq occ] at ne
    exact ⟨z,occ.1,ne⟩
  rw [Records.guide,dite_eq_right ex] at ne
  exact (ne rfl).elim

end
end VCSimpler.FO.Unsigned.FaceTransport
