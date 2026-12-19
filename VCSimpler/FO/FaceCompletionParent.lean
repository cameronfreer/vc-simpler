module

public import VCSimpler.FO.FaceCompletionGrowth

/-! # The trace of a proper part on the boundary, as in §3
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}

open SupportGrade SupportRow
variable {X : Type} [DecidableEq X] {I H : Finset ℕ} {j : ℕ} {B C : Finset X}
  {f : Fin P.n ↪ X} {g : Fin Q.n ↪ X}


variable {k : Keep P Q} {E : Finset (Fin Q.n)}

/-- Each proper part meets the old carrier in an old proper part.
The old carrier itself need not be retained. -/
theorem Step.parent (s : Step k) (part : Q.p.part E) (lt : E.card < Q.n) :
    ∃ U, P.p.part U ∧ U.card < P.n ∧ U.map k.f = E ∩ univ.map k.f := by
  rcases s.cases E part lt with ⟨U,u,sm,rfl⟩ | sub
  · exact ⟨U,u,sm,(inter_eq_left.mpr (map_subset_map.mpr (subset_univ U))).symm⟩
  obtain ⟨A,a,sm,root⟩ := s.root
  have eq : E ∩ A.map k.f = E ∩ univ.map k.f := by
    rw [root,inter_comm (univ.map k.f),← inter_assoc,inter_eq_left.mpr sub]
  have closed := Q.laws.inter part ((k.part _ sm).mp a)
  obtain ⟨U,ua,eu⟩ := subset_map_iff.mp (inter_subset_right : E ∩ A.map k.f ⊆ A.map k.f)
  have small := (card_le_card ua).trans_lt sm
  exact ⟨U,(k.part U small).mpr (eu ▸ closed),small,eu.symm.trans eq⟩

theorem Built.parent (hist : Built k) :
    ∀ E, Q.p.part E → E.card < Q.n →
      ∃ U, P.p.part U ∧ U.card < P.n ∧ U.map k.f = E ∩ univ.map k.f := by
  induction hist with
  | refl =>
    intro E e lt
    exact ⟨E,e,lt,by simp [Keep.refl]⟩
  | @step Q R u v _ s ih =>
    intro E e lt
    obtain ⟨A,a,sm,tr⟩ := s.parent e lt
    obtain ⟨B,b,small,eq⟩ := ih _ a sm
    refine ⟨B,b,small,?_⟩
    change B.map (u.f.trans v.f) = E ∩ univ.map (u.f.trans v.f)
    rw [← map_map,← map_map,eq,map_inter,tr,inter_assoc,
      inter_eq_right.mpr (map_subset_map.mpr (subset_univ _))]

/-- The parent of a part not on the boundary is strictly smaller.
Every point of the difference is new. -/
theorem Built.fresh_parent (hist : Built k) (part : Q.p.part E) (lt : E.card < Q.n)
    (fresh : ¬ E ⊆ univ.map k.f) :
    ∃ U, P.p.part U ∧ U.card < P.n ∧ U.map k.f = E ∩ univ.map k.f ∧
      U.map k.f ⊂ E ∧ (E \ U.map k.f).Nonempty ∧ Disjoint (E \ U.map k.f) (univ.map k.f) := by
  obtain ⟨U,u,sm,eq⟩ := hist.parent E part lt
  have strict : U.map k.f ⊂ E := by
    rw [eq]
    exact ⟨inter_subset_left,fun rev => fresh (rev.trans inter_subset_right)⟩
  refine ⟨U,u,sm,eq,strict,sdiff_nonempty.mpr strict.2,?_⟩
  rw [eq]
  exact disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hy⟩)

/-- In ambient coordinates the intersection lies inside a single
boundary face whenever the old proper parts do. -/
theorem Growth.parent {T U : Diagram ℕ X} {b : Layout P f T I} {c : Layout Q g U H}
    (grow : Growth b c k) (hist : Built k) (e : c.block.part E) (lt : E.card < Q.n) :
    ∃ A, b.block.part A ∧ A.card < P.n ∧ A.map f = E.map g ∩ T.carrier I := by
  rw [c.preserves.parts] at e
  obtain ⟨A,a,sm,eq⟩ := hist.parent E e lt
  refine ⟨A,by rw [b.preserves.parts]; exact a,sm,?_⟩
  rw [← b.cover,← grow.points,← map_map,eq,map_inter,map_map]

end
end VCSimpler.FO.Unsigned.FaceCompletion
