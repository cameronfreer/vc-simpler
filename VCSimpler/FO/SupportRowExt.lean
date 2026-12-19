module

public import VCSimpler.FO.SupportRowLocal

/-! # Independence of row choices from the surrounding diagram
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


variable {E : Diagram ι X} {K : Type} {M : Records X K}

/-- Comparison in fixed point and index coordinates. Only the cells
in the ideal and the rounds seen there have to agree. -/
structure Agree (D E : Diagram ι X) (L : Records X J) (M : Records X K) (I : Finset ι) : Prop where
  ideal : D.Ideal I
  pred : ∀ j ∈ I, D.pred j = E.pred j
  cell : ∀ j ∈ I, D.cell j = E.cell j
  common : ∀ j ∈ I, Common D.data E.data (D.cell j)
  forward : Copies L M (D.carrier I)
  backward : Copies M L (D.carrier I)

theorem Agree.carrier (h : Agree D E L M I) (qi : Q ⊆ I) : D.carrier Q = E.carrier Q :=
  biUnion_congr rfl (fun j hj => h.cell j (qi hj))

theorem Agree.ideal_iff (h : Agree D E L M I) (qi : Q ⊆ I) : D.Ideal Q ↔ E.Ideal Q := by
  constructor
  · intro a j hj
    rw [← h.pred j (qi hj)]
    exact a hj
  · intro a j hj
    rw [h.pred j (qi hj)]
    exact a hj

theorem Agree.symm (h : Agree D E L M I) : Agree E D M L I := by
  have eq := h.carrier (Subset.refl _)
  refine ⟨(h.ideal_iff (Subset.refl _)).mp h.ideal,fun _ hj => (h.pred _ hj).symm,
    fun _ hj => (h.cell _ hj).symm,?_,by rw [← eq]; exact h.backward,by rw [← eq]; exact h.forward⟩
  intro j hj
  rw [← h.cell _ hj]
  exact (h.common _ hj).symm

theorem Agree.sub (h : Agree D E L M I) (hq : D.Ideal Q) (qi : Q ⊆ I) :
    Agree D E L M Q :=
  ⟨hq,fun _ j => h.pred _ (qi j),fun _ j => h.cell _ (qi j),fun _ j => h.common _ (qi j),
    h.forward.sub (D.carrier_mono qi),h.backward.sub (D.carrier_mono qi)⟩

theorem Agree.grade (h : Agree D E L M I) (B : Finset X) : D.grade I B = E.grade I B :=
  Diagram.grade_ext h.ideal h.pred h.cell (fun _ j => (h.common _ j).same.grade) B

theorem Agree.root (h : Agree D E L M I) (hj : j ∈ I) : D.root j = E.root j := by
  rw [Diagram.root,Diagram.root,h.carrier (h.ideal hj),h.pred j hj,h.cell j hj]

theorem Agree.d (h : Agree D E L M I) (hj : j ∈ I) (B : Finset X) : D.d B j = E.d B j := by
  rw [Diagram.d,Diagram.d,(h.common j hj).same.grade _ inter_subset_right,h.cell _ hj]

theorem Agree.a (h : Agree D E L M I) (hj : j ∈ I) (B : Finset X) : D.a B j = E.a B j := by
  rw [Diagram.a,Diagram.a,(h.common j hj).same.grade _
    (inter_subset_right.trans (D.root_sub_cell j)),h.root hj]

theorem Agree.follows (h : Agree D E L M I) (hj : j ∈ I)
    (f : Follows D L B j k r) : Follows E M B j k r := by
  have small := D.cell_sub hj
  have same := guide_ext (h.forward.sub small) (h.backward.sub small) (B ∩ D.cell j)
  unfold Follows at f ⊢
  rw [← h.cell j hj,← h.root hj,← same]
  apply f.trans
  apply (h.common j hj).lift inter_subset_right
  intro t ht
  rw [← f t ht]
  exact inter_subset_right

theorem Agree.good (h : Agree D E L M I) {S : Family ι X}
    (old : ∀ Q, D.Ideal Q → Q ⊂ I → R Q = S Q)
    (g : Good D L R I B r) : Good E M S I B r := by
  refine ⟨g.sub,fun _ ht => g.high _ ((h.grade B).trans_lt ht),?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [← h.cell _ hj]
    exact (h.common j hj).legal inter_subset_right (g.cells _ hj)
  · intro j hj tie
    rw [← h.d hj,← h.grade] at tie
    rw [← h.cell _ hj,g.tie j hj tie,(h.common j hj).cuts inter_subset_right]
  · intro Q hq lt
    have dq := (h.ideal_iff lt.1).mpr hq
    rw [← h.grade,← (h.sub dq lt.1).grade,← h.carrier lt.1,← old _ dq lt]
    exact g.prior Q dq lt
  · intro y mask loss
    rw [← h.carrier (Subset.refl _)] at mask
    rw [← h.carrier (Subset.refl _),← h.grade] at loss ⊢
    obtain ⟨z,e,tr⟩ := h.backward y ⟨D.grade I B,by rwa [mask]⟩
    rw [tr]
    exact g.record z (e.symm.trans mask) (fun eq => loss ((congrFun tr _).trans eq))
  · intro j mx e
    have dj : MaximalIn D I j :=
      ⟨mx.1,(h.ideal_iff (erase_subset j I)).mpr mx.2⟩
    rw [← h.d mx.1,← h.a mx.1] at e
    rw [← h.grade]
    exact h.follows mx.1 (g.policy _ dj e)

/-- Fixed coordinates suffice to compare the choices even before
checking the compatibility of completed roots with the inherited data. -/
theorem plan_ext (h : Agree D E L M I) : plan D L I = plan E M I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    funext B
    rw [plan_eq D L,plan_eq E M]
    congr 1
    funext r
    apply propext
    constructor
    · exact h.good fun Q hq lt => ih Q lt (h.sub hq lt.1)
    · exact h.symm.good fun Q hq lt =>
        (ih Q lt (h.sub ((h.ideal_iff lt.1).mpr hq) lt.1)).symm

theorem row_ext (h : Agree D E L M I) : row D L I = row E M I := by
  funext B
  rw [row,row,plan_ext h,h.grade]

/-- A previously computed retained face supplies exactly the root
agreement needed for the new diagram. No future rows are consulted. -/
theorem root_of_face (hq : D.Retained Q) (qp : Q ⊆ D.pred j)
    (eq : D.carrier Q = D.root j) (a : Agree D E L M Q)
    (grades : ∀ U ⊆ D.carrier Q, E.grade Q U = D.data.grade U)
    (cuts : ∀ U ⊆ D.carrier Q, plan E M Q U = D.data.cuts U) :
    RootRows D (plan D L) j := by
  refine .inr ⟨Q,hq,qp,eq,fun U b => (a.grade U).trans (grades U b),?_⟩
  intro U b
  rw [plan_ext a]
  exact cuts U (by rwa [eq])

end
end VCSimpler.FO.Unsigned.SupportRow
