module

public import VCSimpler.FO.FaceTransportData

/-! # Local comparison of arbitrary families obeying the uniform policy

The proof compares any two solutions. In particular it does not rely
on the witness selector used to define schedule commuting with maps.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceTransport
open Finset UnsignedCode SupportGrade SupportRow
open scoped Classical
noncomputable section

variable {ι κ X Y : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq X] [DecidableEq Y]
  {D : Diagram ι X} {E : Diagram κ Y} {I Q : Finset ι} {j : ι}
  {f : X ↪ Y} {e : ι ↪ κ} {B A C U V : Finset X}
variable {J K : Type} {L : Records X J} {M : Records Y K}
variable {R : Family ι X} {S : Family κ Y}

/-- A solution of the choice rules, including those on all subideals.
Goodness of the input is needed here only for the piece reductions. -/
structure Solution (D : Diagram ι X) (L : Records X J) (I : Finset ι) (R : Family ι X) : Prop where
  coherent : D.Coherent
  ideal : D.Ideal I
  sound : ∀ Q, D.Ideal Q → Q ⊆ I → Correct D L R Q
  base : ∀ Q, D.Ideal Q → Q ⊆ I → ∀ B ⊆ D.carrier Q, Base D L R Q B (R Q B)

theorem Prepared.solution (a : Prepared D L I) : Solution D L I (schedule D L) :=
  ⟨a.ready.coherent,a.ideal,fun _ h q => (a.sub h q).valid,fun _ h q _ b => (a.sub h q).base b⟩

theorem Solution.sub (a : Solution D L I R) (hq : D.Ideal Q) (qi : Q ⊆ I) :
    Solution D L Q R :=
  ⟨a.coherent,hq,fun _ hp pq => a.sound _ hp (pq.trans qi),
    fun _ hp pq => a.base _ hp (pq.trans qi)⟩

theorem Solution.valid (a : Solution D L I R) : Correct D L R I :=
  a.sound I a.ideal (Subset.refl _)

theorem Solution.prior (a : Solution D L I R) : Earlier D L R I :=
  fun _ hq lt => a.sound _ hq lt.1

theorem Solution.record (a : Solution D L I R) (b : B ⊆ D.carrier I)
    (early : ∃ z, Early D L I B z) :
    R I B = clip (D.grade I B) (L.guide (D.carrier I) B) := by
  obtain ⟨z,m,d⟩ := early
  rw [Records.guide_eq (show L.Occupies (D.carrier I) B z from ⟨m,D.grade I B,d⟩)]
  exact (((a.valid B b).record z m d).trans (same_clip _ _).symm).ext
    (a.valid B b).high (fun _ ht => clip_high ht)

theorem Solution.inactive_cell (a : Solution D L I R) (b : B ⊆ D.carrier I)
    (mx : MaximalIn D I j) (eq : D.d B j = D.a B j) :
    restrictTo (D.cell j) (R I B) = clip (D.grade I B)
      (cellRun D.data (B ∩ D.cell j) (D.root j)
        (L.guide (D.cell j) (B ∩ D.cell j)) (restrictTo (D.root j) (R I B))) := by
  have g := a.valid B b
  apply ((g.policy j mx eq).trans (same_clip _ _).symm).ext
  · intro t ht
    rw [restrict_apply,g.high _ ht,empty_inter]
  exact fun _ ht => clip_high ht

theorem Solution.erase (a : Solution D L I R) (b : B ⊆ D.carrier I)
    (mx : MaximalIn D I j) (eq : D.d B j = D.a B j) :
    restrictTo (D.carrier (I.erase j)) (R I B) = R (I.erase j) (B ∩ D.carrier (I.erase j)) := by
  apply a.valid.agree a.prior b mx.2 (erase_subset _ _)
  have tie := D.grade_insert_inactive mx.2 (erase_pre a.ideal mx.1) eq
  rwa [insert_erase mx.1,eq_comm] at tie

namespace Preserves

theorem split (h : Preserves D E L M I e f)
    (a : Solution D L I R) (c : Solution E M (I.map e) S) (b : B ⊆ D.carrier I)
    (eq : insert j Q = I)
    (left : push f (restrictTo (D.carrier Q) (R I B)) =
      restrictTo (E.carrier (Q.map e)) (S (I.map e) (B.map f)))
    (right : push f (restrictTo (D.cell j) (R I B)) =
      restrictTo (E.cell (e j)) (S (I.map e) (B.map f))) :
    push f (R I B) = S (I.map e) (B.map f) := by
  have qi : Q ⊆ I := by rw [← eq]; exact subset_insert _ _
  have ji : j ∈ I := by rw [← eq]; exact mem_insert_self _ _
  rw [push_restrict,h.carrier qi] at left
  rw [push_restrict,h.cell _ ji] at right
  have cover : E.carrier (I.map e) = E.cell (e j) ∪ E.carrier (Q.map e) := by
    rw [← eq,map_insert,E.carrier_insert]
  funext t
  have l := congrFun left t
  have r := congrFun right t
  have src : push f (R I B) t ⊆ E.carrier (I.map e) :=
    h.small (((a.valid B b).sub t).trans b)
  have tgt := ((c.valid _ (h.small b)).sub t).trans (h.small b)
  simp only [restrict_apply] at l r
  exact (inter_eq_left.mpr src).symm.trans (by
    rw [cover,inter_union_distrib_left,r,l,← inter_union_distrib_left,← cover,inter_eq_left.mpr tgt])

theorem active_core (h : Preserves D E L M I e f)
    (a : Solution D L I R) (c : Solution E M (I.map e) S) (b : B ⊆ D.carrier I)
    (old : ∀ Q, D.Ideal Q → Q ⊂ I →
      push f (R Q (B ∩ D.carrier Q)) = S (Q.map e) ((B ∩ D.carrier Q).map f))
    (full : D.core I B = I) (no : ¬ ∃ z, Early D L I B z) :
    push f (R I B) = S (I.map e) (B.map f) := by
  have other : E.core (I.map e) (B.map f) = I.map e := by rw [← h.core,full]
  have left := a.base _ a.ideal (Subset.refl _) _ b full no
  have right := c.base _ c.ideal (Subset.refl _) _ (h.small b) other (mt (h.early B).mpr no)
  rcases a.coherent.core_cases h.ideal full with ⟨j,hj,eq,tie⟩ | small
  · have ej := (mem_map' e).mpr hj
    have hit := (a.coherent.core_cell_iff a.ideal full hj).mpr ⟨eq,tie⟩
    have hit' := (h.d hj B).symm.trans (hit.trans (h.grade B))
    apply h.split a c b (show insert j (D.pred j) = I from eq)
    · have hp := D.ideal_pred j
      have qi := h.ideal hj
      have pr := h.sub hp qi
      have low := old _ hp ⟨qi,fun rev => D.irrefl j (rev hj)⟩
      have lift := push_run (pr.grade (B ∩ D.carrier (D.pred j))) low
        (a.sound _ hp qi _ inter_subset_right).sub
        (fun U _ V => pr.change a.coherent c.coherent U V) (D.root j) (fun _ => ∅)
        (restrictTo (D.root j) (D.data.cuts (B ∩ D.cell j)))
      rw [left.2 j hj hit,h.pred j hj,right.2 (e j) ej hit',push_clip,h.grade]
      congr 1
      unfold across
      rw [lift,push_restrict,h.cuts hj inter_subset_right,h.root hj,map_inter,map_inter,
        h.cell j hj,h.carrier qi,h.pred j hj]
      rw [show push f (fun _ => ∅) = (fun _ => ∅) from funext fun _ => map_empty _]
    rw [(a.valid B b).tie j hj hit,(c.valid _ (h.small b)).tie _ ej hit',
      h.cuts hj inter_subset_right,map_inter,h.cell j hj]
  have small' : ∀ i ∈ I.map e, E.d (B.map f) i < E.grade (I.map e) (B.map f) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    rw [← h.d hj,← h.grade]; exact small j hj
  rw [left.1 small,right.1 small',push_clip,h.grade]
  rfl

theorem erase_step (h : Preserves D E L M I e f)
    (a : Solution D L I R) (c : Solution E M (I.map e) S) (b : B ⊆ D.carrier I)
    (mx : MaximalIn D I j) (eq : D.d B j = D.a B j)
    (old : push f (R (I.erase j) (B ∩ D.carrier (I.erase j))) =
      S ((I.erase j).map e) ((B ∩ D.carrier (I.erase j)).map f)) :
    push f (R I B) = S (I.map e) (B.map f) := by
  have sub := erase_subset j I
  have mx' : MaximalIn E (I.map e) (e j) :=
    ⟨(mem_map' e).mpr mx.1,by rw [← map_erase]; exact (h.ideal_iff sub).mp mx.2⟩
  have eq' := (h.d mx.1 B).symm.trans (eq.trans (h.a mx.1 B))
  have left : push f (restrictTo (D.carrier (I.erase j)) (R I B)) =
      restrictTo (E.carrier ((I.erase j).map e)) (S (I.map e) (B.map f)) := by
    rw [a.erase b mx eq,old,map_inter,h.carrier sub,map_erase,c.erase (h.small b) mx' eq']
  apply h.split a c b (insert_erase mx.1) left
  have small := D.root_sub (erase_pre a.ideal mx.1)
  have root : push f (restrictTo (D.root j) (R I B)) =
      restrictTo (E.root (e j)) (S (I.map e) (B.map f)) := by
    rw [← restrict_twice small,push_restrict,left,← h.carrier sub,
      restrict_twice (map_subset_map.mpr small),h.root mx.1]
  have lift := push_run (h.localGrade j mx.1 (B ∩ D.cell j) inter_subset_right)
    (h.cuts mx.1 inter_subset_right) (fun _ => filter_subset _ _)
    (fun _ u V => h.move a.coherent c.coherent mx.1 (u.trans inter_subset_right) V)
    (D.root j) (L.guide (D.cell j) (B ∩ D.cell j)) (restrictTo (D.root j) (R I B))
  rw [a.inactive_cell b mx eq,c.inactive_cell (h.small b) mx' eq',push_clip,h.grade]
  unfold cellRun
  rw [lift,root,(h.rounds.sub (D.cell_sub mx.1)).guide,map_inter,h.root mx.1,h.cell _ mx.1]

end Preserves

end
end VCSimpler.FO.Unsigned.FaceTransport
