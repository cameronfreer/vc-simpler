module

public import VCSimpler.FO.WideFrame

/-! # Finite rows and agreement between graphs on a set of triangle indices -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

variable {I X : Type}
def Valid (o : I → X) (P : Tests (Vertex X I)) (R : SimpleGraph (Dot I)) : Prop :=
  Basic o R ∧ Sound (graph o R) P
def AgreeOn (R L : SimpleGraph (Dot I)) (D : Set I) : Prop :=
  ∀ a b : Dot I, a.1 ∈ D → b.1 ∈ D → (R.Adj a b ↔ L.Adj a b)
abbrev Row (I : Type) := Finset (Dot I) × Finset (Dot I)

def Lists (level : I → ℕ) (R : SimpleGraph (Dot I)) (i : I) (r : Row I) : Prop :=
  ∀ a : Dot I, level a.1 < level i →
    (R.Adj (i,false) a ↔ a ∈ r.1) ∧ (R.Adj (i,true) a ↔ a ∈ r.2)

end VCSimpler.FO.TriangleGraph.Wide
