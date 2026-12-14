module

public import VCSimpler.FO.TriangleFormulas

/-! # Semantics of tests on the triangle centers -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

variable {V : Type}

abbrev Tests (V : Type) := (k : ℕ) → (Fin k → V) → Prop

/-- Every pattern on existing triangles gives an allowed literal. -/
def Sound (G : SimpleGraph V) (P : Tests V) : Prop :=
  ∀ k, 6 ≤ k → ∀ c a b : Fin k → V, Pattern G c a b → P k c

/-- Every allowed list of distinct centers has a test witness. -/
def Complete (G : SimpleGraph V) (P : Tests V) : Prop :=
  ∀ k, 6 ≤ k → ∀ c : Fin k → V, Function.Injective c →
    (∀ i, Owner G (c i)) → P k c → ∃ a b, Pattern G c a b

end VCSimpler.FO.TriangleGraph
