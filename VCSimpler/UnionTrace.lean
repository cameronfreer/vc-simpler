module

public import VCSimpler.UnionGeometry

/-! # Exact trace and predecessor lifting at every closed set of a union -/

@[expose] public section

namespace VCSimpler

variable {X : Type} [DecidableEq X]

namespace Piece

theorem trace_thin (C : Piece X) {W B V} (h : C.thin W B) (hv : C.closed V) :
    C.thin (W ∩ V) (B ∩ V) := by
  simpa only [thin, cut_inter] using C.legal.trace hv.2 h

theorem lift_thin (C : Piece X) {R B V} (hv : C.closed V) (h : C.thin R (B ∩ V)) :
    ∃ W, C.thin W B ∧ W ∩ V = R ∩ C.points := by
  obtain ⟨w,hw,he⟩ := C.legal.lift hv.2 (show C.tables.Thin (C.cut R) (C.cut B ∩ C.cut V) by
    simpa only [thin, cut_inter] using h)
  refine ⟨C.ambient w, by simpa only [thin,cut_ambient] using hw, ?_⟩
  have eq := congrArg C.ambient he
  have distributes (s t : Finset C.points) : C.ambient (s ∩ t) = C.ambient s ∩ C.ambient t := Finset.map_inter ..
  simpa only [distributes, ambient_cut,Finset.inter_eq_left.mpr hv.1] using eq

end Piece

namespace BinaryJoin

variable [Fintype X] (J : BinaryJoin X) (m : J.Marks)

private theorem inherit_order {C : Piece X}
    (trace : ∀ W B, (J.order m).le W B → C.thin W B)
    (lift : ∀ {R B}, C.thin R B → ∃ W, (J.order m).le W B ∧ W ∩ C.points = R ∩ C.points)
    {W B : Finset X} (hw : W ⊆ C.points) (hb : B ⊆ C.points) :
    (J.order m).le W B ↔ C.thin W B := by
  refine ⟨trace W B, fun h => ?_⟩
  obtain ⟨U,hu,he⟩ := lift h
  rw [Finset.inter_eq_left.mpr ((J.subset_of_le hu).trans hb), Finset.inter_eq_left.mpr hw] at he
  exact he ▸ hu

theorem order_left {W B : Finset X} (hw : W ⊆ J.left.points) (hb : B ⊆ J.left.points) :
    (J.order m).le W B ↔ J.left.thin W B :=
  J.inherit_order m (fun W B h => ((J.order_iff m W B).mp h).1) (J.lift_left m) hw hb

theorem order_right {W B : Finset X} (hw : W ⊆ J.right.points) (hb : B ⊆ J.right.points) :
    (J.order m).le W B ↔ J.right.thin W B :=
  J.inherit_order m (fun W B h => ((J.order_iff m W B).mp h).2.1) (J.lift_right m) hw hb

theorem trace_closed {W B V : Finset X} (hv : J.closed V) (h : (J.order m).le W B) :
    (J.order m).le (W ∩ V) (B ∩ V) := by
  rcases hv with rfl | hl | hr
  · simpa using h
  · apply (J.order_left m (Finset.inter_subset_right.trans hl.1) (Finset.inter_subset_right.trans hl.1)).mpr
    exact J.left.trace_thin ((J.order_iff m W B).mp h).1 hl
  · apply (J.order_right m (Finset.inter_subset_right.trans hr.1) (Finset.inter_subset_right.trans hr.1)).mpr
    exact J.right.trace_thin ((J.order_iff m W B).mp h).2.1 hr

private theorem lift_inside {C : Piece X}
    (lift : ∀ {R B}, C.thin R B → ∃ W, (J.order m).le W B ∧ W ∩ C.points = R ∩ C.points)
    {R B V : Finset X} (hv : C.closed V) (hr : R ⊆ V) (h : C.thin R (B ∩ V)) :
    ∃ W, (J.order m).le W B ∧ W ∩ V = R := by
  obtain ⟨U,hu,he⟩ := C.lift_thin hv h
  obtain ⟨W,hw,eq⟩ := lift hu
  have restrict := congrArg (· ∩ V) eq
  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hv.1, Finset.inter_assoc,
    Finset.inter_eq_right.mpr hv.1, he, Finset.inter_eq_left.mpr (hr.trans hv.1)] at restrict
  exact ⟨W,hw,restrict⟩

theorem lift_closed {R B V : Finset X} (hv : J.closed V) (h : (J.order m).le R (B ∩ V)) :
    ∃ W, (J.order m).le W B ∧ W ∩ V = R := by
  have hr : R ⊆ V := (J.subset_of_le h).trans Finset.inter_subset_right
  rcases hv with rfl | hl | hd
  · exact ⟨R,by simpa using h,Finset.inter_univ R⟩
  · exact J.lift_inside m (J.lift_left m) hl hr ((J.order_iff m ..).mp h).1
  · exact J.lift_inside m (J.lift_right m) hd hr ((J.order_iff m ..).mp h).2.1

end BinaryJoin
end VCSimpler
