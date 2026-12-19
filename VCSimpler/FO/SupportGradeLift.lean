module

public import VCSimpler.FO.SupportGradeChange

/-! # Lifting simultaneous changes

An attachment is over an internal part or a previously completed ideal.
We transport the change on the overlap using the retained tests, and
apply the local lifting law only inside a single cell at a time.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportGrade.Diagram
open Finset UnsignedCode

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  (D : Diagram ι X) {I P Q : Finset ι} {i j : ι} {A B W : Finset X}

/-- For a whole ideal used as a root we need its retained geometry
as well as the agreement of already computed grades. -/
structure Ready : Prop where
  closed : InterClosed D.data.part
  pieces : ∀ j, Union.Presented D.data (D.cell j)
  roots : ∀ j, D.data.part (D.root j)
  source : ∀ j, (∃ i ∈ D.pred j, D.root j ⊆ D.cell i) ∨
    ∃ Q, D.Retained Q ∧ Q ⊆ D.pred j ∧ D.carrier Q = D.root j ∧ D.Matches Q

variable {D} {R T : Finset X}

theorem Ready.coherent (h : D.Ready) : D.Coherent := by
  refine ⟨h.closed,h.pieces,h.roots,fun j => ?_⟩
  rcases h.source j with c | ⟨Q,hq,qp,eq,mq⟩
  · exact .inl c
  exact .inr ⟨Q,hq.ideal,qp,eq,mq⟩

private theorem restrict_eq (eq : W ∩ A = R) (sub : T ⊆ A) :
    W ∩ T = R ∩ T := by rw [← eq,inter_assoc,inter_eq_right.mpr sub]

/-- Reassemble compatible changes. Neither side needs to be a retained
ideal. The three equalities also describe the pieces of a lifted cutoff. -/
theorem paste (hp : D.Ideal P) (out : j ∉ P) (pre : D.pred j ⊆ P)
    (old : D.Sim P (B ∩ D.carrier P) R)
    (next : Change D.data.part D.data.grade (B ∩ D.cell j) T)
    (agree : T ∩ D.root j = R ∩ D.root j) :
    D.Sim (insert j P) (B ∩ D.carrier (insert j P)) (R ∪ T) ∧
      (R ∪ T) ∩ D.carrier P = R ∧ (R ∪ T) ∩ D.cell j = T ∧
      (R ∪ T) ∩ D.root j = R ∩ D.root j := by
  have rp := old.sub.trans inter_subset_right
  have tj := next.1.trans inter_subset_right
  have tp : T ∩ D.carrier P = T ∩ D.root j := by
    rw [← D.cell_inter_carrier hp out pre, ← inter_assoc, inter_eq_left.mpr tj]
  have rj : R ∩ D.cell j = R ∩ D.root j := by
    conv_lhs => rw [← inter_eq_left.mpr rp]
    exact D.inter_carrier_cell hp out pre
  have left : (R ∪ T) ∩ D.carrier P = R := by
    rw [union_inter_distrib_right,inter_eq_left.mpr rp,tp,agree,union_eq_left.mpr inter_subset_left]
  have right : (R ∪ T) ∩ D.cell j = T := by
    rw [union_inter_distrib_right,inter_eq_left.mpr tj,rj,← agree,union_eq_right.mpr inter_subset_left]
  refine ⟨⟨?_,?_⟩,left,right,restrict_eq left (D.root_sub pre)⟩
  · rw [D.carrier_insert,inter_union_distrib_left,union_comm (B ∩ D.cell j)]
    exact union_subset_union old.sub next.1
  · intro i hi
    rw [inter_assoc,inter_eq_right.mpr (D.cell_sub hi)]
    rcases mem_insert.mp hi with rfl | ip
    · rw [right]; exact next
    rw [restrict_eq left (D.cell_sub ip)]
    simpa only [inter_assoc,inter_eq_right.mpr (D.cell_sub ip)] using old.onCell ip

variable (h : D.Ready)
include h

/-- A change on any ideal gives an ordinary change at each available root. -/
theorem Ready.change_root (pre : D.pred j ⊆ P) (s : D.Sim P B W) :
    Change D.data.part D.data.grade (B ∩ D.root j) (W ∩ D.root j) := by
  rcases h.source j with ⟨i,ip,sub⟩ | ⟨Q,hq,qp,cq,mq⟩
  · exact s.internal h.closed (pre ip) (h.roots j) sub
  rw [← cq]
  exact (h.coherent.matched_change_iff hq mq inter_subset_right).mpr (s.restrict (qp.trans pre))

/-- Lift one step, keeping the old output grade by making the new cell
inactive on the output mask. -/
theorem Ready.lift_step (hp : D.Ideal P) (out : j ∉ P) (pre : D.pred j ⊆ P)
    (s : D.Sim P (B ∩ D.carrier P) R) :
    ∃ W, D.Sim (insert j P) (B ∩ D.carrier (insert j P)) W ∧
      W ∩ D.carrier P = R ∧ D.grade (insert j P) W = D.grade P R := by
  have req := h.change_root pre s
  rw [inter_assoc,inter_eq_right.mpr (D.root_sub pre)] at req
  have law := ((h.pieces j).tests h.closed
    (show B ∩ D.cell j ⊆ D.cell j from inter_subset_right) (h.roots j)).lifts
  obtain ⟨T,next,agree,g⟩ := law (R := R ∩ D.root j)
    (by rw [inter_assoc,inter_eq_right.mpr (D.root_sub_cell j)]; exact req)
  obtain ⟨both,left,right,root⟩ := paste hp out pre s next agree
  have inactive : D.d (R ∪ T) j = D.a (R ∪ T) j := by
    rw [d,a,right,root,g]
  refine ⟨_,both,left,?_⟩
  rw [D.grade_insert_inactive hp pre inactive,← D.grade_trace hp (R ∪ T),left]

/-- A simultaneous reduction of a subideal lifts to one of the big ideal
with exactly the requested output grade. -/
theorem Ready.lift_ideal (hq : D.Ideal Q) (hi : D.Ideal I) (sub : Q ⊆ I)
    (s : D.Sim Q (B ∩ D.carrier Q) R) :
    ∃ W, D.Sim I (B ∩ D.carrier I) W ∧ W ∩ D.carrier Q = R ∧
      D.grade I W = D.grade Q R := by
  refine D.ideal_induction (motive := fun P => ∃ W, D.Sim P (B ∩ D.carrier P) W ∧
    W ∩ D.carrier Q = R ∧ D.grade P W = D.grade Q R) hq hi sub
    ⟨R,s,inter_eq_left.mpr (s.sub.trans inter_subset_right),rfl⟩ ?_
  rintro P j hp qp out pre _ ⟨T,st,tr,g⟩
  obtain ⟨W,sw,wt,gw⟩ := h.lift_step hp out pre st
  exact ⟨W,sw,(restrict_eq wt (D.carrier_mono qp)).trans tr,gw.trans g⟩

/-- Lift a cell reduction. The recursion on the predecessor ideal is
needed only for roots internal to an earlier cell. -/
theorem Ready.lift_cell (hi : D.Ideal I) (hj : j ∈ I)
    (s : Change D.data.part D.data.grade (B ∩ D.cell j) R) :
    ∃ W, D.Sim I (B ∩ D.carrier I) W ∧ W ∩ D.cell j = R ∧
      D.grade I W = D.data.grade R := by
  induction I using Finset.strongInductionOn generalizing j R with
  | _ I ih =>
    have hp := D.ideal_pred j
    have req := s.restrict h.closed (h.roots j)
    rw [inter_assoc,inter_eq_right.mpr (D.root_sub_cell j)] at req
    have old : ∃ T, D.Sim (D.pred j) (B ∩ D.carrier (D.pred j)) T ∧
        T ∩ D.root j = R ∩ D.root j ∧
        D.grade (D.pred j) T = D.data.grade (R ∩ D.root j) := by
      rcases h.source j with ⟨i,ip,small⟩ | ⟨Q,hq,qp,cq,mq⟩
      · have law := ((h.pieces i).tests h.closed
          (show B ∩ D.cell i ⊆ D.cell i from inter_subset_right) (h.roots j)).lifts
        obtain ⟨U,su,tu,gu⟩ := law (R := R ∩ D.root j)
          (by rw [inter_assoc,inter_eq_right.mpr small]; exact req)
        obtain ⟨T,st,tt,gt⟩ := ih _ ⟨hi hj,fun rev => D.irrefl j (rev hj)⟩ hp ip su
        exact ⟨T,st,(restrict_eq tt small).trans tu,gt.trans gu⟩
      · rw [← cq] at req ⊢
        have sq := (h.coherent.matched_change_iff hq mq inter_subset_right).mp req
        obtain ⟨T,st,tt,gt⟩ := h.lift_ideal hq.ideal hp qp sq
        exact ⟨T,st,tt,gt.trans (mq inter_subset_right)⟩
    obtain ⟨T,st,tt,gt⟩ := old
    obtain ⟨both,left,right,root⟩ := paste hp (D.irrefl j) (Subset.refl _) st s tt.symm
    have equal : D.grade (D.pred j) (T ∪ R) = D.a (T ∪ R) j := by
      rw [← D.grade_trace hp (T ∪ R),left,gt,a,root,tt]
    have g : D.grade (D.principal j) (T ∪ R) = D.data.grade R := by
      rw [D.grade_principal_of_eq (h.coherent.a_le_d _ _) equal,d,right]
    obtain ⟨W,sw,tw,gw⟩ := h.lift_ideal (D.ideal_principal j) hi (D.principal_sub hi hj) both
    exact ⟨W,sw,(restrict_eq tw (D.cell_sub (mem_insert_self _ _))).trans right,gw.trans g⟩

theorem Ready.lift_internal (hi : D.Ideal I) (hj : j ∈ I)
    (a : D.data.part A) (small : A ⊆ D.cell j)
    (s : Change D.data.part D.data.grade (B ∩ A) R) :
    ∃ W, D.Sim I (B ∩ D.carrier I) W ∧ W ∩ A = R ∧ D.grade I W = D.data.grade R := by
  have law := ((h.pieces j).tests h.closed
    (show B ∩ D.cell j ⊆ D.cell j from inter_subset_right) a).lifts
  obtain ⟨U,su,tu,gu⟩ := law (R := R)
    (by rw [inter_assoc,inter_eq_right.mpr small]; exact s)
  obtain ⟨W,sw,tw,gw⟩ := h.lift_cell hi hj su
  exact ⟨W,sw,(restrict_eq tw small).trans tu,gw.trans gu⟩

/-- Clause (ii) in the same form as the unsigned binary amalgam. -/
theorem Ready.lifts_part (hi : D.Retained I) (b : B ⊆ D.carrier I)
    (a : D.data.part A) (sub : A ⊆ D.carrier I) :
    Lifts D.data.part (D.grade I) B A := by
  intro R req
  rcases hi.located a sub with ⟨j,hj,small⟩ | ⟨Q,hq,qi,rfl⟩
  · have s := (h.coherent.change_cell_iff hi.ideal hj (inter_subset_right.trans small)).mp req
    obtain ⟨W,sw,tw,gw⟩ := h.lift_internal hi.ideal hj a small s
    rw [inter_eq_left.mpr b] at sw
    exact ⟨W,(h.coherent.change_iff hi b).mpr sw,tw,gw.trans
      (h.coherent.grade_cell hi.ideal hj (req.1.trans (inter_subset_right.trans small))).symm⟩
  · have s := (h.coherent.change_iff hi (inter_subset_left.trans b)).mp req
    have sq := s.mono qi
    obtain ⟨W,sw,tw,gw⟩ := h.lift_ideal hq hi.ideal qi sq
    rw [inter_eq_left.mpr b] at sw
    exact ⟨W,(h.coherent.change_iff hi b).mpr sw,tw,gw.trans
      (D.grade_of_subset hq hi.ideal qi (req.1.trans inter_subset_right)).symm⟩

/-- The part predicate may also mention blocks outside the ideal. Intersect
first so that this version directly fits `Union.Local.lifts`. -/
theorem Ready.lifts (hi : D.Retained I) (b : B ⊆ D.carrier I)
    (a : D.data.part A) : Lifts D.data.part (D.grade I) B A := by
  intro R req
  have ar := h.closed hi.part a
  obtain ⟨W,sw,tw,gw⟩ := h.lifts_part hi b ar inter_subset_left (R := R)
    (by rw [← inter_assoc,inter_eq_left.mpr b]; exact req)
  rw [← inter_assoc,inter_eq_left.mpr (sw.1.trans b)] at tw
  exact ⟨W,sw,tw,gw⟩

end VCSimpler.FO.Unsigned.SupportGrade.Diagram
