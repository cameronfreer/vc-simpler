module

public import VCSimpler.FO.TriangleModel

/-! # A fixed set of centers and countably many pairs of tips -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame

abbrev Dot := ℕ × Bool
abbrev Vertex (X : Type) := X ⊕ Dot

def mate (a : Dot) : Dot := (a.1, !a.2)

variable {X : Type}

/-- There are arbitrarily late pairs at every center. -/
def Rich (o : ℕ → X) : Prop := ∀ x N, ∃ n, N ≤ n ∧ o n = x

def adj (o : ℕ → X) (R : SimpleGraph Dot) : Vertex X → Vertex X → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr a => o a.1 = x
  | .inr a, .inl x => o a.1 = x
  | .inr a, .inr b => R.Adj a b

def graph (o : ℕ → X) (R : SimpleGraph Dot) : SimpleGraph (Vertex X) where
  Adj := adj o R
  symm := by
    constructor
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact (show R.Adj a b from h).symm
  loopless := ⟨by
    rintro (x | a)
    · exact id
    · exact R.irrefl⟩

structure Basic (o : ℕ → X) (R : SimpleGraph Dot) : Prop where
  pair : ∀ a, R.Adj a (mate a)
  same : ∀ a b : Dot, o a.1 = o b.1 → R.Adj a b → b = mate a
  free : ∀ a b c, ¬ Tri R a b c

end VCSimpler.FO.TriangleGraph.Frame
