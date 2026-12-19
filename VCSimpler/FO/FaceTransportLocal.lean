module

public import VCSimpler.FO.SupportRowTrace

/-! # The extra choice rule on a full core

The policy on inactive pieces already uses the least lift. For a full
core we also fix the flat cap and the lift through a tied predecessor
ideal. The ordinary §2 validity and root predicates are shared.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceTransport
open Finset UnsignedCode SupportGrade SupportRow
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X] {J : Type}

abbrev Guided (D : Diagram ι X) (L : Records X J) := Follows D L
abbrev Sound (D : Diagram ι X) (L : Records X J) := Good D L
abbrev Correct (D : Diagram ι X) (L : Records X J) := Valid D L
abbrev Earlier (D : Diagram ι X) (L : Records X J) := Prior D L

/-- The canonical lift to the old ideal when its grade ties the root.
No labelled priority is needed here, since an early departure is handled
on the whole core first. -/
def across (D : Diagram ι X) (R : Family ι X) (j : ι) (B : Finset X) : Seq X :=
  run (D.tests (D.pred j)) (D.grade (D.pred j)) (R (D.pred j))
    (B ∩ D.carrier (D.pred j)) (D.root j) (fun _ => ∅)
    (restrictTo (D.root j) (D.data.cuts (B ∩ D.cell j)))

/-- Only full cores without a recorded early departure need a tie-break.
A tied cell determines the whole extension by the least-lift rule.
In the absence of a tie the cap is constant. -/
def Base (D : Diagram ι X) (L : Records X J) (R : Family ι X)
    (I : Finset ι) (B : Finset X) (r : Seq X) : Prop :=
  D.core I B = I → (¬ ∃ z, Early D L I B z) →
    ((∀ j ∈ I, D.d B j < D.grade I B) → r = clip (D.grade I B) (stay B)) ∧
    ∀ j ∈ I, D.d B j = D.grade I B →
      restrictTo (D.carrier (D.pred j)) r = clip (D.grade I B) (across D R j B)

end
end VCSimpler.FO.Unsigned.FaceTransport
