module

public import VCSimpler.FO.AuxiliaryRepaint
public import VCSimpler.FO.AuxiliaryCutFinish
public import VCSimpler.FO.AuxiliaryCutAgreement

/-! # The first-order graph spectrum

The lower bound uses the path built for each prescribed infinite system.
For the reverse bound and thinness, advance finite diagrams on already
marked paths and lift the resulting moves to whole triangles.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open Cardinal TriangleGraph

theorem countingAndMatching : CountingAndMatching :=
  CutLift.Concrete.cutExtension.countingAndMatching

/-- The countable models of the graph theory have exactly aleph-one
isomorphism types and admit no nonempty perfect antichain. -/
theorem graph_spectrum :
    #(NatModel.Types graphTheory) = ℵ₁ ∧
      ∀ P : Set (NatModel graphTheory), Perfect P → P.Nonempty →
        ∃ G ∈ P, ∃ H ∈ P, G ≠ H ∧ Nonempty (G.graph ≃g H.graph) :=
  graphTheory_spectrum realizesSystems countingAndMatching

end VCSimpler.FO.Auxiliary
