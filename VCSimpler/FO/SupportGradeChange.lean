module

public import VCSimpler.FO.SupportGradeBound

/-! # Simultaneous reductions and equal-grade rigidity

On an auxiliary ideal a reduction is tested independently on its cells.
For a retained ideal we identify this predicate with the existing
`Unsigned.Change` for its computed grade. No auxiliary ideal is declared
closed in order to do so.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportGrade.Diagram
open Finset UnsignedCode

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  (D : Diagram ι X) {I P Q : Finset ι} {i j : ι} {A B W : Finset X}

/-- Simultaneous changes on traces in each cell, in the original coordinates. -/
structure Sim (I : Finset ι) (B W : Finset X) : Prop where
  sub : W ⊆ B
  onCell : ∀ ⦃j⦄, j ∈ I →
    Change D.data.part D.data.grade (B ∩ D.cell j) (W ∩ D.cell j)

/-- An internal part or a whole subideal. -/
def Located (I : Finset ι) (A : Finset X) : Prop :=
  (∃ j ∈ I, A ⊆ D.cell j) ∨ ∃ Q, D.Ideal Q ∧ Q ⊆ I ∧ D.carrier Q = A

/-- The geometry needed to check all nested reduction tests on a
retained ideal. Parts in a retained face must themselves have a location
inside that face. -/
structure Retained (I : Finset ι) : Prop where
  ideal : D.Ideal I
  part : D.data.part (D.carrier I)
  cases : ∀ ⦃E⦄, D.data.part E → E ⊆ D.carrier I →
    (∃ j ∈ I, E ⊆ D.cell j) ∨
    ∃ Q, D.Ideal Q ∧ Q ⊆ I ∧ D.carrier Q = E ∧
      ∀ ⦃A⦄, D.data.part A → A ⊆ E → D.Located Q A

variable {D} {E R : Finset X}

theorem Retained.located (hi : D.Retained I) (a : D.data.part A)
    (sub : A ⊆ D.carrier I) : D.Located I A := by
  rcases hi.cases a sub with c | ⟨Q,hq,qi,cq,_⟩
  · exact .inl c
  exact .inr ⟨Q,hq,qi,cq⟩

theorem Sim.refl (D : Diagram ι X) (I : Finset ι) (B : Finset X) : D.Sim I B B :=
  ⟨Subset.refl _,fun _ _ => Change.refl _⟩

theorem Sim.trans (s : D.Sim I B W) (t : D.Sim I W R) : D.Sim I B R :=
  ⟨t.sub.trans s.sub,fun _ hj => (s.onCell hj).trans (t.onCell hj)⟩

theorem Sim.empty (D : Diagram ι X) (I : Finset ι) (B : Finset X) : D.Sim I B ∅ := by
  refine ⟨empty_subset _,fun j _ => ?_⟩
  rw [empty_inter]
  exact Change.empty D.data.grade_zero_iff _

theorem Sim.mono (s : D.Sim I B W) (sub : Q ⊆ I) : D.Sim Q B W :=
  ⟨s.sub,fun _ hj => s.onCell (sub hj)⟩

theorem Sim.restrict (s : D.Sim I B W) (sub : Q ⊆ I) :
    D.Sim Q (B ∩ D.carrier Q) (W ∩ D.carrier Q) := by
  refine ⟨inter_subset_inter_right s.sub,fun j hj => ?_⟩
  rw [inter_assoc, inter_assoc, inter_eq_right.mpr (D.cell_sub hj)]
  exact s.onCell (sub hj)

theorem Sim.internal (s : D.Sim I B W) (cl : InterClosed D.data.part)
    (hj : j ∈ I) (a : D.data.part A) (sub : A ⊆ D.cell j) :
    Change D.data.part D.data.grade (B ∩ A) (W ∩ A) := by
  simpa only [inter_assoc,inter_eq_right.mpr sub] using (s.onCell hj).restrict cl a

private theorem fix_smaller (fix : W ∩ E = B ∩ E) (sub : A ⊆ E) : W ∩ A = B ∩ A := by
  simpa only [inter_assoc,inter_eq_right.mpr sub] using congrArg (· ∩ A) fix

variable (h : D.Coherent)
include h

private theorem fix_on_cell (s : D.Sim I B W) (hj : j ∈ I)
    (a : D.data.part A) (sub : A ⊆ D.cell j)
    (eq : D.data.grade (B ∩ A) = D.d B j) (fix : W ∩ A = B ∩ A) :
    W ∩ D.cell j = B ∩ D.cell j := by
  apply (s.onCell hj).rigid a (h.pieces j).part sub inter_subset_right
  · rw [inter_assoc,inter_eq_right.mpr sub]; exact eq
  · rw [inter_assoc,inter_assoc,inter_eq_right.mpr sub,fix]

theorem Coherent.rigid_ideal (hi : D.Ideal I) (hq : D.Ideal Q) (sub : Q ⊆ I)
    (s : D.Sim I B W) (eq : D.grade Q B = D.grade I B)
    (fix : W ∩ D.carrier Q = B ∩ D.carrier Q) :
    W ∩ D.carrier I = B ∩ D.carrier I := by
  have keep := (D.grade_eq_iff hq hi sub).mp eq
  refine D.ideal_induction (motive := fun P => W ∩ D.carrier P = B ∩ D.carrier P)
    hq hi sub fix ?_
  intro P j _ qp out pre pi ih
  have ji := pi (mem_insert_self j P)
  have low : D.a B j = D.d B j := by
    rcases (h.a_le_d B j).eq_or_lt with e | lt
    · exact e
    exact (out (qp (keep (D.mem_active.mpr ⟨ji,lt⟩)))).elim
  have fj := fix_on_cell h s ji (h.roots j) (D.root_sub_cell j) low
    (fix_smaller ih (D.root_sub pre))
  rw [D.carrier_insert, inter_union_distrib_left, inter_union_distrib_left, fj, ih]

theorem Coherent.rigid_cell (hi : D.Ideal I) (hj : j ∈ I)
    (s : D.Sim I B W) (eq : D.d B j = D.grade I B)
    (fix : W ∩ D.cell j = B ∩ D.cell j) :
    W ∩ D.carrier I = B ∩ D.carrier I := by
  induction I using Finset.strongInductionOn generalizing j with
  | _ I ih =>
    have hp := D.ideal_pred j
    have hc := D.ideal_principal j
    have sub := D.principal_sub hi hj
    have tie : D.grade (D.principal j) B = D.grade I B :=
      le_antisymm (D.grade_mono hc hi sub B)
        (eq.ge.trans (h.d_le_grade hc (mem_insert_self _ _) B))
    have er := (h.grade_insert_right_iff hp (D.irrefl j) (Subset.refl _)).mp
      (tie.trans eq.symm)
    have fr := fix_smaller fix (D.root_sub_cell j)
    have sp := s.mono (hi hj)
    suffices fp : W ∩ D.carrier (D.pred j) = B ∩ D.carrier (D.pred j) by
      apply h.rigid_ideal hi hc sub s tie
      rw [principal,D.carrier_insert,inter_union_distrib_left,inter_union_distrib_left,fix,fp]
    rcases h.source j with ⟨i,ip,small⟩ | ⟨Q,hq,qp,cq,mq⟩
    · have low := ((h.pieces i).tests h.closed
        (show B ∩ D.cell i ⊆ D.cell i from inter_subset_right) (h.roots j)).mono
      rw [inter_assoc,inter_eq_right.mpr small] at low
      have tie' : D.d B i = D.grade (D.pred j) B :=
        le_antisymm (h.d_le_grade hp ip B) (er.le.trans low)
      have fi := fix_on_cell h sp ip (h.roots j) small (er.symm.trans tie'.symm) fr
      exact ih _ ⟨hi hj,fun rev => D.irrefl j (rev hj)⟩ hp ip sp tie' fi
    · apply h.rigid_ideal hp hq qp sp
      · rw [← D.grade_trace hq B,mq inter_subset_right,cq]
        exact er.symm
      · rw [cq]; exact fr

theorem Coherent.rigid_located (hi : D.Ideal I) (s : D.Sim I B W)
    (a : D.data.part A) (whereA : D.Located I A)
    (eq : D.grade I (B ∩ A) = D.grade I B) (fix : W ∩ A = B ∩ A) :
    W ∩ D.carrier I = B ∩ D.carrier I := by
  rcases whereA with ⟨j,hj,sub⟩ | ⟨Q,hq,qi,rfl⟩
  · have low := ((h.pieces j).tests h.closed
      (show B ∩ D.cell j ⊆ D.cell j from inter_subset_right) a).mono
    rw [inter_assoc,inter_eq_right.mpr sub] at low
    rw [h.grade_cell hi hj (inter_subset_right.trans sub)] at eq
    have tie := le_antisymm (h.d_le_grade hi hj B) (eq.ge.trans low)
    exact h.rigid_cell hi hj s tie (fix_on_cell h s hj a sub (eq.trans tie.symm) fix)
  · rw [D.grade_subideal hq hi qi] at eq
    exact h.rigid_ideal hi hq qi s eq fix

/-- Comparison for any retained trace with a location in this ideal.
The ambient grade is computed by the formula, even for mixed masks. -/
theorem Coherent.mono_located (hi : D.Ideal I) (a : D.data.part A)
    (whereA : D.Located I A) (B : Finset X) : D.grade I (B ∩ A) ≤ D.grade I B := by
  rcases whereA with ⟨j,hj,sub⟩ | ⟨Q,hq,qi,rfl⟩
  · have low := ((h.pieces j).tests h.closed
      (show B ∩ D.cell j ⊆ D.cell j from inter_subset_right) a).mono
    rw [inter_assoc,inter_eq_right.mpr sub] at low
    rw [h.grade_cell hi hj (inter_subset_right.trans sub)]
    exact low.trans (h.d_le_grade hi hj B)
  · rw [D.grade_subideal hq hi qi]
    exact D.grade_mono hq hi qi B

theorem Coherent.change_cell_iff (hi : D.Ideal I) (hj : j ∈ I) (b : B ⊆ D.cell j) :
    Change D.data.part (D.grade I) B W ↔ Change D.data.part D.data.grade B W := by
  have eq (A : Finset X) := h.grade_cell hi hj
    (show B ∩ A ⊆ D.cell j from inter_subset_left.trans b)
  simp only [Change,eq]

/-- On a retained ideal the formula gives exactly the simultaneous
reductions, including tests between two proper parts. -/
theorem Coherent.change_iff (hi : D.Retained I) (b : B ⊆ D.carrier I) :
    Change D.data.part (D.grade I) B W ↔ D.Sim I B W := by
  constructor
  · intro ch
    exact ⟨ch.1,fun j hj => (h.change_cell_iff hi.ideal hj inter_subset_right).mp
      (ch.restrict h.closed (h.pieces j).part)⟩
  intro s
  have test (A E : Finset X) (a : D.data.part A) (e : D.data.part E)
      (ae : A ⊆ E) (ei : E ⊆ D.carrier I) (eq : D.grade I (B ∩ A) = D.grade I (B ∩ E))
      (fix : W ∩ A = B ∩ A) : W ∩ E = B ∩ E := by
    rcases hi.cases e ei with ⟨j,hj,sub⟩ | ⟨Q,hq,qi,rfl,loc⟩
    · have t := ((h.change_cell_iff hi.ideal hj inter_subset_right).mpr (s.onCell hj)).2 a e ae
      simp only [inter_assoc,inter_eq_right.mpr sub,inter_eq_right.mpr (ae.trans sub)] at t
      exact t eq fix
    · rw [D.grade_subideal hq hi.ideal qi,
        D.grade_of_subset hq hi.ideal qi (inter_subset_right.trans ae)] at eq
      exact h.rigid_located hq (s.mono qi) a (loc a ae) eq fix
  refine ⟨s.sub,fun A E a e ae eq fix => ?_⟩
  have t := test _ _ (h.closed hi.part a) (h.closed hi.part e)
    (inter_subset_inter_left ae) inter_subset_left
  simp only [← inter_assoc, inter_eq_left.mpr b, inter_eq_left.mpr (s.sub.trans b)] at t
  exact t eq fix

theorem Coherent.matched_change_iff (hi : D.Retained I) (matchI : D.Matches I)
    (b : B ⊆ D.carrier I) :
    Change D.data.part D.data.grade B W ↔ D.Sim I B W := by
  rw [← h.change_iff hi b]
  have eq (A : Finset X) := matchI (show B ∩ A ⊆ D.carrier I from inter_subset_left.trans b)
  simp only [Change,eq]

end VCSimpler.FO.Unsigned.SupportGrade.Diagram
