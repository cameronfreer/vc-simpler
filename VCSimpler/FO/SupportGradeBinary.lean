module

public import VCSimpler.FO.SupportGradeBasic

/-! # The two sides of an ideal extension

Some roots are internal to a single piece, others are whole previously
completed ideals. We derive the comparison with the predecessor grade from
these two alternatives. The grade can increase by more than one when a
large piece is attached, so the strict case does not assert a binary formula.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportGrade.Diagram
open Finset UnsignedCode

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  (D : Diagram ι X) {I P Q : Finset ι} {i j : ι} {A B W : Finset X}

/-- A previously completed ideal uses the grades computed on that ideal. -/
def Matches (Q : Finset ι) : Prop :=
  ∀ ⦃B⦄, B ⊆ D.carrier Q → D.grade Q B = D.data.grade B

/-- Local block laws in common coordinates and the two allowed sources
of roots. The empty root is the empty ideal. -/
structure Coherent : Prop where
  closed : InterClosed D.data.part
  pieces : ∀ j, Union.Presented D.data (D.cell j)
  roots : ∀ j, D.data.part (D.root j)
  source : ∀ j, (∃ i ∈ D.pred j, D.root j ⊆ D.cell i) ∨
    ∃ Q, D.Ideal Q ∧ Q ⊆ D.pred j ∧ D.carrier Q = D.root j ∧ D.Matches Q

theorem grade_empty (hi : D.Ideal I) : D.grade I ∅ = 0 := by
  rw [D.grade_eq hi]
  simp [active, a, d]

theorem matches_empty : D.Matches ∅ := by
  intro B sub
  rw [D.carrier_empty] at sub
  rw [subset_empty.mp sub, D.grade_empty D.ideal_empty, D.data.empty]

theorem active_fresh (h : D.a B j < D.d B j) :
    ∃ x ∈ B, x ∈ D.cell j ∧ x ∉ D.root j := by
  have sub : B ∩ D.root j ⊆ B ∩ D.cell j :=
    inter_subset_inter_left (D.root_sub_cell j)
  have ne : B ∩ D.root j ≠ B ∩ D.cell j := fun e => h.ne (congrArg D.data.grade e)
  obtain ⟨x,hx,nx⟩ := (ssubset_iff_of_subset sub).mp (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
  obtain ⟨xb,xd⟩ := mem_inter.mp hx
  exact ⟨x, xb, xd, fun xr => nx (mem_inter.mpr ⟨xb,xr⟩)⟩

theorem fresh_outside (hq : D.Ideal Q) (nj : j ∉ Q) {x : X}
    (xd : x ∈ D.cell j) (xr : x ∉ D.root j) : x ∉ D.carrier Q := by
  intro h
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp h
  have ne : i ≠ j := by rintro rfl; exact nj hi
  exact xr (mem_inter.mpr ⟨xd,D.overlap ne (fun t => nj (hq hi t)) (mem_inter.mpr ⟨xi,xd⟩)⟩)

theorem grade_of_subset (hq : D.Ideal Q) (hi : D.Ideal I) (sub : Q ⊆ I)
    (b : B ⊆ D.carrier Q) : D.grade I B = D.grade Q B := by
  symm
  apply (D.grade_eq_iff hq hi sub).mpr
  intro j hj
  obtain ⟨x,xb,xd,xr⟩ := D.active_fresh (D.mem_active.mp hj).2
  by_contra nj
  exact D.fresh_outside hq nj xd xr (b xb)

theorem grade_subideal (hq : D.Ideal Q) (hi : D.Ideal I) (sub : Q ⊆ I)
    (B : Finset X) : D.grade I (B ∩ D.carrier Q) = D.grade Q B :=
  (D.grade_of_subset hq hi sub inter_subset_right).trans (D.grade_trace hq B)

theorem grade_insert_inactive (hp : D.Ideal P) (sub : D.pred j ⊆ P)
    (eq : D.d B j = D.a B j) : D.grade (insert j P) B = D.grade P B := by
  symm
  apply (D.grade_eq_iff hp (D.ideal_insert hp sub) (subset_insert j P)).mpr
  intro i hi
  obtain ⟨ih,lt⟩ := D.mem_active.mp hi
  exact (mem_insert.mp ih).resolve_left (by rintro rfl; exact lt.ne eq.symm)

private theorem term_insert_le (P : Finset ι) (B : Finset X) (i j : ι) :
    D.term (insert j P) B i ≤ D.term P B i + 1 := by
  have sub : D.active (insert j P) B \ D.principal i ⊆ insert j (D.active P B \ D.principal i) := by
    intro l hl
    obtain ⟨al,nl⟩ := mem_sdiff.mp hl
    obtain ⟨lm,lt⟩ := D.mem_active.mp al
    rcases mem_insert.mp lm with rfl | m
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨D.mem_active.mpr ⟨m,lt⟩,nl⟩)
  have h := (card_le_card sub).trans (card_insert_le _ _)
  unfold term
  omega

/-- The right side retains its grade whenever the predecessor trace
has exactly the root grade. This step needs only the local comparison. -/
theorem grade_principal_of_eq (had : D.a B j ≤ D.d B j)
    (eq : D.grade (D.pred j) B = D.a B j) :
    D.grade (D.principal j) B = D.d B j := by
  rcases had.eq_or_lt with e | lt
  · exact (D.grade_insert_inactive (D.ideal_pred j) (Subset.refl _) e.symm).trans (eq.trans e)
  have mem : j ∈ D.active (D.principal j) B :=
    D.mem_active.mpr ⟨mem_insert_self _ _,lt⟩
  have val : D.term (D.principal j) B j = D.d B j := by
    have sub : D.active (D.principal j) B ⊆ D.principal j :=
      fun _ h => (D.mem_active.mp h).1
    simp [term,eq,Finset.sdiff_eq_empty_iff_subset.mpr sub]
  refine Nat.le_antisymm ((D.grade_le_iff (D.ideal_principal j)).mpr ?_)
    (val ▸ D.term_le (D.ideal_principal j) mem)
  intro i hi
  obtain ⟨ip,il⟩ := D.mem_active.mp hi
  rcases mem_insert.mp ip with rfl | ip
  · exact val.le
  have low := D.term_le (D.ideal_pred j) (D.mem_active.mpr ⟨ip,il⟩)
  exact (D.term_insert_le (D.pred j) B i j).trans
    (Nat.succ_le_of_lt (lt_of_le_of_lt (low.trans eq.le) lt))

variable {D} (h : D.Coherent)

include h in
theorem Coherent.a_le_d (B : Finset X) (j : ι) : D.a B j ≤ D.d B j := by
  have test := ((h.pieces j).tests h.closed
    (show B ∩ D.cell j ⊆ D.cell j from inter_subset_right) (h.roots j)).mono
  rwa [inter_assoc, inter_eq_right.mpr (D.root_sub_cell j)] at test

include h in
theorem Coherent.grade_cell (hi : D.Ideal I) (hj : j ∈ I) (b : B ⊆ D.cell j) :
    D.grade I B = D.data.grade B := by
  induction I using Finset.strongInductionOn generalizing j B with
  | _ I ih =>
    have hp := D.ideal_pred j
    have pre : D.pred j ⊂ I := ⟨hi hj, fun sub => D.irrefl j (sub hj)⟩
    have tr : B ∩ D.carrier (D.pred j) = B ∩ D.root j := by
      rw [root, ← inter_assoc, inter_eq_left.mpr b]
    have eq : D.grade (D.pred j) B = D.a B j := by
      rw [← D.grade_trace hp B,tr]
      rcases h.source j with ⟨i,ip,sub⟩ | ⟨Q,hq,sub,cq,mq⟩
      · exact ih _ pre hp ip (inter_subset_right.trans sub)
      · have bq : B ∩ D.root j ⊆ D.carrier Q := by rw [cq]; exact inter_subset_right
        exact (D.grade_of_subset hq hp sub bq).trans (mq bq)
    have small := b.trans (D.cell_sub (show j ∈ D.principal j from mem_insert_self _ _))
    rw [D.grade_of_subset (D.ideal_principal j) hi (D.principal_sub hi hj) small,
      D.grade_principal_of_eq (h.a_le_d B j) eq, d,inter_eq_left.mpr b]

include h in
theorem Coherent.d_le_grade (hi : D.Ideal I) (hj : j ∈ I) (B : Finset X) :
    D.d B j ≤ D.grade I B := by
  induction I using Finset.strongInductionOn generalizing j with
  | _ I ih =>
    rcases (h.a_le_d B j).eq_or_lt with eq | lt
    · rw [← eq]
      refine le_trans ?_ (D.grade_mono (D.ideal_pred j) hi (hi hj) B)
      rcases h.source j with ⟨i,ip,sub⟩ | ⟨Q,hq,sub,cq,mq⟩
      · have pre : D.pred j ⊂ I := ⟨hi hj, fun t => D.irrefl j (t hj)⟩
        have test := ((h.pieces i).tests h.closed
          (show B ∩ D.cell i ⊆ D.cell i from inter_subset_right) (h.roots j)).mono
        rw [inter_assoc, inter_eq_right.mpr sub] at test
        exact test.trans (ih _ pre (D.ideal_pred j) ip)
      · refine le_trans ?_ (D.grade_mono hq (D.ideal_pred j) sub B)
        unfold a
        rw [← cq, ← mq inter_subset_right, D.grade_trace hq]
    · have t := D.term_le hi (D.mem_active.mpr ⟨hj,lt⟩)
      unfold term at t
      omega

include h in
theorem Coherent.a_le_pred (B : Finset X) (j : ι) : D.a B j ≤ D.grade (D.pred j) B := by
  rcases h.source j with ⟨i,ip,sub⟩ | ⟨Q,hq,sub,cq,mq⟩
  · have test := ((h.pieces i).tests h.closed
      (show B ∩ D.cell i ⊆ D.cell i from inter_subset_right) (h.roots j)).mono
    rw [inter_assoc, inter_eq_right.mpr sub] at test
    exact test.trans (h.d_le_grade (D.ideal_pred j) ip B)
  · unfold a
    rw [← cq, ← mq inter_subset_right, D.grade_trace hq]
    exact D.grade_mono hq (D.ideal_pred j) sub B

include h in
theorem Coherent.grade_insert_of_left (hp : D.Ideal P)
    (sub : D.pred j ⊆ P) (eq : D.grade P B = D.a B j) :
    D.grade (insert j P) B = D.d B j := by
  have hpj := D.ideal_pred j
  have hpi := D.ideal_insert hp sub
  have ep := le_antisymm ((D.grade_mono hpj hp sub B).trans eq.le) (h.a_le_pred B j)
  have keep := (D.grade_eq_iff hpj hp sub).mp (ep.trans eq.symm)
  have keep' : D.active (insert j P) B ⊆ D.principal j := by
    intro i hi
    obtain ⟨ih,lt⟩ := D.mem_active.mp hi
    rcases mem_insert.mp ih with e | m
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (keep (D.mem_active.mpr ⟨m,lt⟩))
  have old := (D.grade_eq_iff (D.ideal_principal j) hpi (insert_subset_insert _ sub)).mpr keep'
  exact old.symm.trans (D.grade_principal_of_eq (h.a_le_d B j) ep)

include h in
theorem Coherent.grade_insert_strict (hp : D.Ideal P) (out : j ∉ P) (sub : D.pred j ⊆ P)
    (lc : D.a B j < D.grade P B) (ld : D.a B j < D.d B j) :
    max (D.grade P B) (D.d B j) < D.grade (insert j P) B := by
  have hi := D.ideal_insert hp sub
  have hj : j ∈ D.active (insert j P) B := D.mem_active.mpr ⟨mem_insert_self _ _,ld⟩
  refine max_lt (D.grade_strict hp hi (subset_insert j P) ⟨j,hj,out⟩) ?_
  have t := D.term_le hi hj
  unfold term at t
  rcases (h.a_le_pred B j).eq_or_lt with e | l
  · have gap : D.grade (D.pred j) B ≠ D.grade P B := (e ▸ lc).ne
    have ne : D.active (insert j P) B \ D.principal j ≠ ∅ := by
      intro empty
      have small := Finset.sdiff_eq_empty_iff_subset.mp empty
      apply gap
      refine (D.grade_eq_iff (D.ideal_pred j) hp sub).mpr fun i ai => ?_
      have ci := small (D.active_mono (subset_insert j P) ai)
      exact (mem_insert.mp ci).resolve_left (by
        intro eq; exact out (eq ▸ (D.mem_active.mp ai).1))
    have := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
    omega
  · rw [ite_eq_left l] at t
    omega

include h in
theorem Coherent.grade_insert_left_iff (hp : D.Ideal P) (out : j ∉ P) (sub : D.pred j ⊆ P) :
    D.grade (insert j P) B = D.grade P B ↔ D.d B j = D.a B j := by
  refine ⟨fun eq => ?_, D.grade_insert_inactive hp sub⟩
  have keep := (D.grade_eq_iff hp (D.ideal_insert hp sub) (subset_insert j P)).mp eq.symm
  exact (h.a_le_d B j).eq_or_lt.elim Eq.symm fun lt =>
    (out (keep (D.mem_active.mpr ⟨mem_insert_self _ _,lt⟩))).elim

include h in
theorem Coherent.grade_insert_right_iff (hp : D.Ideal P) (out : j ∉ P) (sub : D.pred j ⊆ P) :
    D.grade (insert j P) B = D.d B j ↔ D.grade P B = D.a B j := by
  refine ⟨fun eq => ?_,h.grade_insert_of_left hp sub⟩
  have le := (h.a_le_pred B j).trans (D.grade_mono (D.ideal_pred j) hp sub B)
  rcases (h.a_le_d B j).eq_or_lt with e | l
  · exact (D.grade_insert_inactive hp sub e.symm).symm.trans (eq.trans e.symm)
  rcases le.eq_or_lt with e | lt
  · exact e.symm
  have := h.grade_insert_strict hp out sub lt l
  omega

end VCSimpler.FO.Unsigned.SupportGrade.Diagram
