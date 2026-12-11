module

public import VCSimpler.UnionTrace

/-! # Minimality on nested closed subcharts of a union -/

@[expose] public section

namespace VCSimpler

variable {X : Type} [DecidableEq X]

namespace Piece

theorem minimal_iff_ambient (C : Piece X) {B V : Finset X} (hv : V ⊆ C.points) :
    C.minimal B V ↔ ∀ W, C.thin W B → W ∩ V = B ∩ V → W ∩ C.points = B ∩ C.points := by
  constructor
  · intro hm W hw he
    exact C.cut_eq_iff.mp (hm _ hw (by simpa only [← C.cut_inter] using congrArg C.cut he))
  · intro hm w hw he
    have eq := congrArg C.ambient he
    change C.ambient (w ∩ C.cut V) = C.ambient (C.cut B ∩ C.cut V) at eq
    rw [← C.cut_inter, ambient, Finset.map_inter] at eq
    change C.ambient w ∩ C.ambient (C.cut V) = C.ambient (C.cut (B ∩ V)) at eq
    rw [ambient_cut, ambient_cut, Finset.inter_eq_left.mpr hv,
      Finset.inter_eq_left.mpr (Finset.inter_subset_right.trans hv)] at eq
    have equal := hm (C.ambient w) (by simpa only [thin,cut_ambient] using hw) eq
    simpa only [cut_ambient] using C.cut_eq_iff.mpr equal

theorem minimal_of_contained (C : Piece X) {B V : Finset X} (hv : V ⊆ C.points)
    (hb : B ∩ C.points ⊆ V) : C.minimal B V := by
  apply (C.minimal_iff_ambient hv).mpr
  intro W hw eq
  have hs : W ∩ C.points ⊆ B ∩ C.points := by
    intro x hx
    obtain ⟨hw',hc⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨C.mem_cut.mp (Tables.subset_of_thin C.legal hw
      ((C.mem_cut (x := ⟨x,hc⟩)).mpr hw')),hc⟩
  have shrink (U : Finset X) (hu : U ∩ C.points ⊆ V) : U ∩ V = U ∩ C.points := by
    apply Finset.Subset.antisymm
    · exact Finset.inter_subset_inter_left hv
    · exact Finset.subset_inter Finset.inter_subset_left hu
  rwa [shrink _ (hs.trans hb),shrink _ hb] at eq

end Piece

namespace BinaryJoin

variable [Fintype X] (J : BinaryJoin X) (m : J.Marks)

private theorem minimal_factor {C : Piece X}
    (trace : ∀ {W B}, (J.order m).le W B → C.thin W B)
    (lift : ∀ {R B}, C.thin R B → ∃ W, (J.order m).le W B ∧ W ∩ C.points = R ∩ C.points)
    {B V : Finset X} (hv : V ⊆ C.points) :
    J.MinimalOver m B V ↔ J.MinimalOver m B C.points ∧ C.minimal B V := by
  have cut (S : Finset X) : S ∩ C.points ∩ V = S ∩ V := by
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hv]
  constructor
  · intro hm
    refine ⟨fun W hw he => hm W hw (by simpa only [cut] using congrArg (· ∩ V) he),
      (C.minimal_iff_ambient hv).mpr ?_⟩
    intro R hr he
    obtain ⟨W,hw,eq⟩ := lift hr
    have eqV : W ∩ V = R ∩ V := by simpa only [cut] using congrArg (· ∩ V) eq
    rw [hm W hw (eqV.trans he)] at eq
    exact eq.symm
  · rintro ⟨hm,ht⟩ W hw eq
    exact hm W hw ((C.minimal_iff_ambient hv).mp ht W (trace hw) eq)

theorem minimal_factor_left {B V} (hv : V ⊆ J.left.points) :
    J.MinimalOver m B V ↔ J.MinimalOver m B J.left.points ∧ J.left.minimal B V :=
  J.minimal_factor m (fun hw => ((J.order_iff m ..).mp hw).1) (J.lift_left m) hv

theorem minimal_factor_right {B V} (hv : V ⊆ J.right.points) :
    J.MinimalOver m B V ↔ J.MinimalOver m B J.right.points ∧ J.right.minimal B V :=
  J.minimal_factor m (fun hw => ((J.order_iff m ..).mp hw).2.1) (J.lift_right m) hv

end BinaryJoin
end VCSimpler
