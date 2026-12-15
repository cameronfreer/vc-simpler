module

public import VCSimpler.FO.AuxiliarySpectrum
public import VCSimpler.FO.AuxiliaryConsistency
public import TauCeti.ModelTheory.Counting.FirstOrder

/-! # The graph counterexample in TauCeti's formulation -/

public section

namespace VCSimpler.FO

open Cardinal TauCeti.RelationalConfiguration
open TriangleGraph Auxiliary

/-- The relational presentations of the graph theory have exactly the
same isomorphism types as its simple graph models on ℕ. -/
theorem Auxiliary.graphTheory_presentation_count :
    #(Quotient ((isoSetoid HubFormulas.lang ℕ).comap
      (Subtype.val : modelsOfTheory (V := ℕ) graphTheory → _))) = ℵ₁ := by
  have h := NatModel.range_code (T := graphTheory) graphTheory (fun _ => Iff.rfl)
  have sub : simpleAxioms ⊆ graphTheory := fun _ a => .inl (.inl (.inl a))
  rw [Set.inter_eq_self_of_subset_right (modelsOfTheory_anti sub)] at h
  let e := Equiv.ofInjective (NatModel.code (T := graphTheory)) NatModel.code_embedding.injective
  rw [← h, ← graph_spectrum.1]
  symm
  exact mk_congr (Quotient.congr e fun _ _ => Iff.rfl)

/-- The graph theory refutes the perfect-set form of the first-order Vaught conjecture. -/
theorem not_firstOrderVaughtConjecture : ¬ TauCeti.FirstOrderVaughtConjecture := by
  intro vc
  have dichotomy := TauCeti.firstOrderVaughtConjecture_iff.mp vc
    HubFormulas.lang graphTheory graphTheory_isComplete
  have few := dichotomy.resolve_right (Setoid.isThinOn_iff.mp countingAndMatching.thin_presentations)
  exact aleph0_lt_aleph_one.not_ge
    (graphTheory_presentation_count.symm.trans_le (mk_le_aleph0_iff.mpr few))

end VCSimpler.FO
