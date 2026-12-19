module

public import VCSimpler.FO.FaceBoundary

/-! # Obtaining the boundary layout from a cover by completed faces -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds Completion
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n : ℕ} {T : Diagram ℕ X}
  {I : Finset ℕ} {f : Fin n ↪ X} {l : Fin n → Mark J} {C B : Finset X}


variable {L : Records X J} {H : Finset ℕ}

/-- The data carried by a completed face in common coordinates. A proper
retained part is either internal or a retained subideal. Equalities of
grades and rows are required only on the face itself. -/
structure Completed (T : Diagram ℕ X) (L : Records X J) (H : Finset ℕ) : Prop where
  retained : T.Retained H
  grades : T.Matches H
  cuts : ∀ B ⊆ T.carrier H, plan T L H B = T.data.cuts B
  admitted : ∃ m, ∃ e : Fin m ↪ X, univ.map e = T.carrier H ∧ Admissible (enumerate T.data e)
  parts : ∀ C, T.data.part C → C ⊂ T.carrier H →
    (∃ j ∈ H, C ⊆ T.cell j) ∨ ∃ V, T.Retained V ∧ V ⊆ H ∧ T.carrier V = C
  roots : Roots T L H
  legal : ∀ j ∈ H, ∀ z, Legal T.data.part T.data.grade T.data.cuts
    (L.mask z ∩ T.cell j) (restrictTo (T.cell j) (L.cut z))

omit [LinearOrder J] in
/-- Agreement on subideals follows from the §2 choice on the containing
completed face. It need not be postulated separately for every subblock. -/
theorem Completed.old (done : Completed T L H) (h : T.Ready) (legal : L.OnCells T)
    (hi : H ⊆ I) (a : T.data.part C) (sub : C ⊆ T.carrier H) : Old T L I C := by
  by_cases eq : C = T.carrier H
  · subst C
    exact .inr ⟨H,done.retained,hi,rfl,done.grades,done.cuts⟩
  rcases done.parts C a (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩) with
    ⟨j,hj,small⟩ | ⟨V,hv,vh,rfl⟩
  · exact .inl ⟨j,hi hj,small⟩
  have v := valid_plan h legal done.retained.ideal done.roots
  refine .inr ⟨V,hv,vh.trans hi,rfl,?_,?_⟩
  · intro B b
    rw [← T.grade_of_subset hv.ideal done.retained.ideal vh b]
    exact done.grades (b.trans sub)
  · intro B b
    rw [← v.within (prior_plan h legal done.roots) done.retained.ideal hv.ideal vh b]
    exact done.cuts _ (b.trans sub)

/-- Every boundary cell and every proper retained part belongs to a
completed face. The sole assertion about the entire boundary as a part
is membership in the part predicate. -/
structure Cover (T : Diagram ℕ X) (I : Finset ℕ) (f : Fin n ↪ X) (l : Fin n → Mark J) : Prop where
  ready : T.Ready
  ideal : T.Ideal I
  points : univ.map f = T.carrier I
  whole : T.data.part (T.carrier I)
  unused : ∀ i ∉ I, T.cell i = ∅ ∧ T.pred i = ∅
  cells : ∀ j ∈ I, ∃ H, H ⊆ I ∧ T.carrier H ⊂ T.carrier I ∧
    Completed T (labels l f) H ∧ j ∈ H
  parts : ∀ C, T.data.part C → C ⊂ T.carrier I →
    ∃ H, H ⊆ I ∧ T.carrier H ⊂ T.carrier I ∧ Completed T (labels l f) H ∧ C ⊆ T.carrier H

namespace Cover
variable (d : Cover T I f l)
include d

theorem legal : (labels l f).OnCells T := by
  intro z j
  by_cases hj : j ∈ I
  · obtain ⟨H,_,_,done,mem⟩ := d.cells _ hj
    exact done.legal _ mem z
  rw [(d.unused j hj).1,inter_empty]
  have eq : restrictTo ∅ ((labels l f).cut z) = stay ∅ :=
    funext fun _ => inter_empty _
  rw [eq]; exact stay_legal _ _

theorem pieces : Pieces T I f l := by
  refine ⟨d.ready,d.ideal,d.points,d.whole,?_,d.unused,d.legal,?_,?_,?_⟩
  · intro j hj
    obtain ⟨H,_,lt,_,mem⟩ := d.cells _ hj
    have small := (card_le_card (T.cell_sub mem)).trans_lt (card_lt_card lt)
    rwa [← d.points,card_map,card_univ,Fintype.card_fin] at small
  · intro j hj
    obtain ⟨H,_,_,done,mem⟩ := d.cells _ hj
    exact done.roots _ mem
  · intro C a lt
    obtain ⟨H,hi,_,done,sub⟩ := d.parts C a lt
    exact done.old d.ready d.legal hi a sub
  · intro C a lt
    obtain ⟨H,_,sm,done,sub⟩ := d.parts C a lt
    obtain ⟨m,e,eq,adm⟩ := done.admitted
    exact ⟨m,e,by rwa [eq],by rwa [eq],adm⟩

theorem layout : FaceCompletion.Layout d.pieces.stage f d.pieces.diagram I :=
  d.pieces.layout

end Cover

/-- Replacing the provisional ambient data by the computed table does
not change the result of the simultaneous construction. -/
theorem Pieces.block_eq (b : Pieces T I f l) : b.layout.block = b.provisional := by
  have parts : b.layout.block.part = b.provisional.part := b.layout.preserves.parts
  have grades : b.layout.block.grade = b.provisional.grade := by
    funext B
    exact (b.agree.grade (B.map f)).symm
  have rows : b.layout.block.row = b.provisional.row := by
    funext B x
    exact congrFun (congrFun (row_ext b.agree).symm (B.map f)) (f x)
  generalize b.layout.block = p, b.provisional = q at parts grades rows ⊢
  cases p; cases q
  dsimp only at parts grades rows
  cases parts; cases grades; cases rows; rfl

/-- Complete the boundary in the given point coordinates. The final
remainder grade is the original diagram grade at each round. -/
theorem Cover.finish [Infinite X] (d : Cover T I f l) (large : 1 < n) :
    ∃ Q, ∃ k : Keep d.pieces.stage Q, ∃ g : Fin Q.n ↪ X, ∃ U : Diagram ℕ X, ∃ H,
      ∃ c : FaceCompletion.Layout Q g U H, FaceCompletion.Built k ∧
        FaceCompletion.Growth d.layout c k ∧ Admissible c.block ∧ Labelled c.block Q.l ∧
        (∀ i, c.block.grade (mask Q.l i) = T.grade I ((mask l i).map f)) ∧
        (last l = ∅ → last Q.l = ∅) := by
  obtain ⟨Q,k,g,U,H,c,built,grow,adm,lab,grades,dep⟩ := d.pieces.finish large
  refine ⟨Q,k,g,U,H,c,built,grow,adm,lab,?_,dep⟩
  intro i
  exact (grades i).trans (d.pieces.agree.grade ((mask l i).map f)).symm

end
end VCSimpler.FO.Unsigned.FaceBoundary
