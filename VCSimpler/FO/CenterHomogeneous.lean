module

public import VCSimpler.FO.AuxiliaryPrimeModelGraph

/-! # Homogeneity of the structure on the centers -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language

/-- Tuples with the same complete first-order type are automorphic. -/
def Homogeneous (M : Type) [lang.Structure M] : Prop :=
  ∀ (ι : Type) [Finite ι] (x y : ι → M), (∀ φ : lang.Formula ι, φ.Realize x ↔ φ.Realize y) →
    ∃ e : M ≃[lang] M, ∀ i, e (x i) = y i

end VCSimpler.FO.Auxiliary.PrimeModel
