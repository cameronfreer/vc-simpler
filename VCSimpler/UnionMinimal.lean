module

public import VCSimpler.UnionTrace

/-! # Minimality on nested closed subcharts of a union -/

@[expose] public section

namespace VCSimpler

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X]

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
