module

public import VCSimpler.FO.SupportRowExtend

/-! # Construction of the row after adding a maximal inactive cell
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


variable {J : Type} {L : Records X J} {R : Family ι X}


theorem inactive (h : D.Ready) (l : L.OnCells D)
    (hp : D.Ideal P) (out : j ∉ P) (pre : D.pred j ⊆ P)
    (pr : Prior D L R (insert j P)) (src : RootRows D R j)
    (b : B ⊆ D.carrier (insert j P)) (e : D.d B j = D.a B j) :
    ∃ r, Good D L R (insert j P) B r := by
  have hi := D.ideal_insert hp pre
  have pi := subset_insert j P
  have v := pr P hp ⟨pi,fun rev => out (rev (mem_insert_self _ _))⟩
  have prior := pr.sub pi
  have f := v.back_root prior h hp pre src
  let a := B ∩ D.carrier P
  let c := B ∩ D.cell j
  let k := D.grade (insert j P) B
  let s := R P a
  have g := v a inter_subset_right
  have grade : D.grade P a = k := (D.grade_trace hp B).trans (D.grade_insert_inactive hp pre e).symm
  have ca : c ∩ D.root j = a ∩ D.root j :=
    (inter_small (D.root_sub_cell j)).trans (inter_small f.sub).symm
  have root := (f.legal_iff inter_subset_right).mp
    (v.trace_local prior h hp (B := a) inter_subset_right f.part f.loc)
  rw [← ca] at root
  let u := L.guide (D.cell j) c
  let T := lift D.data c (D.root j) u (restrictTo (D.root j) s)
  obtain ⟨lt,tr⟩ := lift_legal (h.pieces j) h.closed inter_subset_right f.part
    (inactive_grade e) u root
  have high : ∀ t, k < t → s t = ∅ := fun t ht => g.high _ (grade.trans_lt ht)
  have hit : restrictTo (D.root j) s = restrictTo (D.root j) (clip k T) := by
    unfold T s
    rw [restrict_clip,tr]
    apply (same_clip _ _).symm.ext _ (fun _ ht => clip_high ht)
    intro t ht
    rw [restrict_apply,g.high t (grade.trans_lt ht),empty_inter]
  obtain ⟨w,sub,wl,wr⟩ := glue_seq hp out pre g.sub (clip_sub (legal_sub lt) k) hit
  have fr : Follows D L B j k w := by
    unfold Follows
    rw [wr,restrict_of_eq wl f.sub]
    exact same_clip _ _
  have small (i) (ip : i ∈ P) : a ∩ D.cell i = B ∩ D.cell i := inter_small (D.cell_sub ip)
  have oldTie (i) (ip : i ∈ P) (tie : D.d B i = k) : D.d a i = D.grade P a := by
    rw [grade,Diagram.d,small i ip]
    exact tie
  refine ⟨w,⟨sub,glue_high b sub (by rw [wl]; exact high)
    (by rw [wr]; exact fun _ ht => clip_high ht),?_,?_,
    fun _ hq small => extend_fits h.coherent hp out pre e v pr wl fr hq small,
    fun _ mask loss => extend_record h.coherent l hp pre e v b sub wl fr ⟨mask,loss⟩,?_⟩⟩
  · intro i mi
    rcases mem_insert.mp mi with eq | ip
    · subst i
      rw [wr]
      exact lt.truncate D.data.grade_zero_iff (h.coherent.d_le_grade hi (mem_insert_self _ _) B)
    rw [restrict_of_eq wl (D.cell_sub ip),← small _ ip]
    exact g.cells _ ip
  · intro i mi tie
    rcases mem_insert.mp mi with eq | ip
    · subst i
      have rt := v.tie_local prior h.coherent hp (B := a) inter_subset_right f.part f.loc
        (by rw [f.grade _ inter_subset_right,← ca,inactive_grade e,grade]; exact tie)
      rw [f.cuts _ inter_subset_right,← ca] at rt
      rw [wr]
      exact cap_of_trace (h.pieces j) h.closed inter_subset_right f.part
        (inactive_grade e) lt tie (tr.trans rt)
    rw [restrict_of_eq wl (D.cell_sub ip),← small _ ip]
    exact g.tie i ip (oldTie _ ip tie)
  · intro i mx same
    rcases mem_insert.mp mx.1 with eq | ip
    · subst i; exact fr
    have old := g.policy i (mx.sub hp pi ip) (trace_inactive ip same)
    rw [grade] at old
    unfold Follows
    rw [restrict_of_eq wl (D.cell_sub ip),restrict_of_eq wl (D.root_sub (hp ip))]
    exact old.of_trace ip

end
end VCSimpler.FO.Unsigned.SupportRow
