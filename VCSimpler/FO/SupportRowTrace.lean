module

public import VCSimpler.FO.SupportRowBasic

/-! # Transfer of legal schedules between ideals, cells and completed roots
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


/-- A trace backed by the original table and its computed counterpart. -/
structure Backed (D : Diagram ι X) (R : Family ι X) (I : Finset ι) (A : Finset X) : Prop where
  loc : D.Located I A
  part : D.data.part A
  sub : A ⊆ D.carrier I
  grade : ∀ U ⊆ A, D.grade I U = D.data.grade U
  cuts : ∀ U ⊆ A, R I U = D.data.cuts U
  change : ∀ U ⊆ A, ∀ W, Change (D.tests I) (D.grade I) U W ↔
    Change D.data.part D.data.grade U W

theorem Backed.legal_iff (f : Backed D R I A) (b : B ⊆ A) :
    Legal (D.tests I) (D.grade I) (R I) B s ↔
      Legal D.data.part D.data.grade D.data.cuts B s := by
  constructor
  · intro l
    refine ⟨l.positive,l.nested,?_,?_,fun t ht => ?_⟩
    · have c := l.cap
      rwa [f.grade B b,f.cuts B b] at c
    · rw [← f.grade B b]
      exact (f.change B b _).mp l.start
    exact (f.change _ ((legal_sub l t).trans b) _).mp (l.step t ((f.grade B b).le.trans ht))
  · intro l
    refine ⟨l.positive,l.nested,?_,?_,fun t ht => ?_⟩
    · rw [f.grade B b,f.cuts B b]; exact l.cap
    · rw [f.grade B b]; exact (f.change B b _).mpr l.start
    exact (f.change _ ((legal_sub l t).trans b) _).mpr (l.step t ((f.grade B b).ge.trans ht))

theorem Valid.back_cell (v : Valid D L R I) (h : D.Coherent)
    (hi : D.Ideal I) (hj : j ∈ I) (a : D.data.part A) (sub : A ⊆ D.cell j) :
    Backed D R I A := by
  refine ⟨.inl ⟨j,hj,sub⟩,a,sub.trans (D.cell_sub hj),
    fun _ b => h.grade_cell hi hj (b.trans sub),
    fun B b => (v B (b.trans (sub.trans (D.cell_sub hj)))).atCell h hi hj (b.trans sub),?_⟩
  intro B b W
  have bc := b.trans sub
  rw [h.change_tests hi]
  constructor
  · intro s
    have t := s.onCell hj
    rwa [inter_eq_left.mpr bc,inter_eq_left.mpr (s.sub.trans bc)] at t
  intro t
  exact (h.change_tests hi).mp (((h.change_cell_iff hi hj bc).mpr t).forget fun _ e => e.1)

theorem Valid.back_root (v : Valid D L R I) (pr : Prior D L R I) (h : D.Ready)
    (hi : D.Ideal I) (pre : D.pred j ⊆ I) (src : RootRows D R j) :
    Backed D R I (D.root j) := by
  have cuts := fun (U : Finset X) (b : U ⊆ D.root j) => root_rows src h.coherent hi pre v pr b
  rcases src with ⟨i,ip,small⟩ | ⟨Q,hq,qp,cq,mq,_⟩
  · exact v.back_cell h.coherent hi (pre ip) (h.roots j) small
  have qi := qp.trans pre
  refine ⟨.inr ⟨Q,hq.ideal,qi,cq⟩,h.roots j,D.root_sub pre,?_,cuts,?_⟩
  · intro U b
    rw [← cq] at b
    exact (D.grade_of_subset hq.ideal hi qi b).trans (mq b)
  intro U b W
  rw [← cq] at b
  rw [h.coherent.change_tests hi,h.sim_subideal_iff hi hq.ideal qi b,
    h.coherent.matched_change_iff hq mq b]

theorem Valid.legal (v : Valid D L R I) (h : D.Coherent)
    (hi : D.Ideal I) (b : B ⊆ D.carrier I) :
    Legal (D.tests I) (D.grade I) (R I) B (R I B) := by
  have w := (v B b).whole h hi b
  exact ⟨w.positive,w.nested,.inl fun _ _ => rfl,w.start,w.step⟩

theorem Valid.trace_ideal (v : Valid D L R I) (pr : Prior D L R I)
    (h : D.Ready) (hi : D.Ideal I) (b : B ⊆ D.carrier I) (hq : D.Ideal Q) (qi : Q ⊆ I) :
    Legal (D.tests I) (D.grade I) (R I) (B ∩ D.carrier Q)
      (restrictTo (D.carrier Q) (R I B)) := by
  apply (h.legal_subideal_iff hi hq qi inter_subset_right).mpr
  apply h.coherent.legal_of_cells hq inter_subset_right (fun _ => inter_subset_right)
  · unfold Permitted
    rw [D.grade_trace hq, v.within pr hi hq qi inter_subset_right]
    exact (v.smaller b hq qi).imp_right And.right
  · intro i iq
    simp only [inter_assoc,inter_eq_right.mpr (D.cell_sub iq)]
    exact (v B b).cells i (qi iq)

theorem Valid.trace_local (v : Valid D L R I) (pr : Prior D L R I)
    (h : D.Ready) (hi : D.Ideal I) (b : B ⊆ D.carrier I) (a : D.data.part A)
    (loc : D.Located I A) :
    Legal (D.tests I) (D.grade I) (R I) (B ∩ A) (restrictTo A (R I B)) := by
  rcases loc with ⟨j,hj,small⟩ | ⟨Q,hq,qi,rfl⟩
  · apply ((v.back_cell h.coherent hi hj a small).legal_iff inter_subset_right).mpr
    have law := (h.pieces j).tests h.closed
      (show B ∩ D.cell j ⊆ D.cell j from inter_subset_right) a
    have l := ((v B b).cells j hj).restrict h.closed a law.mono law.legal
    simp only [restrictTo,inter_assoc,inter_eq_right.mpr small] at l
    exact l
  exact v.trace_ideal pr h hi b hq qi

theorem Valid.tie_local (v : Valid D L R I) (pr : Prior D L R I)
    (h : D.Coherent) (hi : D.Ideal I) (b : B ⊆ D.carrier I) (a : D.data.part A)
    (loc : D.Located I A) (eq : D.grade I (B ∩ A) = D.grade I B) :
    restrictTo A (R I B) = R I (B ∩ A) := by
  rcases loc with ⟨j,hj,small⟩ | ⟨Q,hq,qi,rfl⟩
  · have law := (h.pieces j).tests h.closed
      (show B ∩ D.cell j ⊆ D.cell j from inter_subset_right) a
    have t := law.mono
    rw [inter_assoc,inter_eq_right.mpr small] at t
    have backed := v.back_cell h hi hj a small
    rw [backed.grade _ inter_subset_right] at eq
    have tie := le_antisymm (h.d_le_grade hi hj B) (eq.ge.trans t)
    have same : D.data.grade (B ∩ D.cell j ∩ A) = D.data.grade (B ∩ D.cell j) := by
      rw [inter_assoc,inter_eq_right.mpr small,eq]; exact tie.symm
    rw [← restrict_twice small,(v B b).tie _ hj tie,
      cuts_tie (h.pieces j) h.closed inter_subset_right a same,
      inter_assoc,inter_eq_right.mpr small,backed.cuts _ inter_subset_right]
  · rw [D.grade_subideal hq hi qi] at eq
    exact (v.agree pr b hq qi eq).trans (v.within pr hi hq qi inter_subset_right).symm

theorem Valid.trace_cell_of_legal (v : Valid D L R I) (h : D.Coherent)
    (hi : D.Ideal I) (b : B ⊆ D.carrier I) (hj : j ∈ I)
    (l : Legal (D.tests I) (D.grade I) (R I) B s) :
    Legal D.data.part D.data.grade D.data.cuts (B ∩ D.cell j) (restrictTo (D.cell j) s) := by
  have f := v.back_cell h hi hj (h.pieces j).part (Subset.refl _)
  apply (f.legal_iff inter_subset_right).mp
  exact l.restrict (h.tests_closed I) ⟨f.part,j,hj,Subset.refl _⟩
    (h.mono_located hi f.part f.loc B)
    ((f.legal_iff inter_subset_right).mpr ((v B b).cells j hj))

theorem Valid.lift_root (v : Valid D L R I) (pr : Prior D L R I)
    (h : D.Ready) (hi : D.Ideal I) (b : B ⊆ D.carrier I) (f : Backed D R I A)
    (eq : D.grade I B = D.data.grade (B ∩ A))
    (l : Legal D.data.part D.data.grade D.data.cuts (B ∩ A) r) :
    ∃ s, Legal (D.tests I) (D.grade I) (R I) B s ∧ restrictTo A s = r := by
  have root := (f.legal_iff inter_subset_right).mpr l
  have e := (f.grade _ inter_subset_right).trans eq.symm
  have zero : D.grade I B = 0 → B = ∅ := by
    rw [h.coherent.grade_zero_iff hi,inter_eq_left.mpr b]
    exact id
  have tie := v.tie_local pr h.coherent hi b f.part f.loc e
  obtain ⟨s,w⟩ := root.lift_of_grade_eq e zero (v.legal h.coherent hi b)
    (fun _ wb => h.lifts_tests hi (wb.trans b) f.part f.loc)
    (fun t _ => congrFun tie t)
  exact ⟨s,w.legal,funext w.trace⟩

end
end VCSimpler.FO.Unsigned.SupportRow
