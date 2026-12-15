module

public import VCSimpler.FO.TrianglePresentation
public import VCSimpler.FO.TriangleGeneric
public import Mathlib.Computability.Primrec.List

/-! # Finite data for building a graph on prescribed centers -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

abbrev Edges := List (Dot × Dot)

/-- The list records only edges between pairs. Partner edges are implicit. -/
def tips (E : Edges) : SimpleGraph Dot where
  Adj a b := b = mate a ∨ (a ≠ b ∧ ((a,b) ∈ E ∨ (b,a) ∈ E))
  symm := by
    constructor
    intro a b h
    rcases h with rfl | ⟨ne,e⟩
    · left
      simp [mate]
    · exact .inr ⟨ne.symm, e.symm⟩
  loopless := ⟨by
    rintro ⟨i,b⟩
    cases b <;> simp [mate]⟩

def Short (n : ℕ) (E : Edges) : Prop :=
  ∀ e ∈ E, e.1.1 < n ∧ e.2.1 < n

def allowed (P : List ℕ → Prop) : Tests ℕ := fun _ c => P (List.ofFn c)

/-- Local conditions on the first n pairs, using a table of allowed tests. -/
def Safe (o : ℕ → ℕ) (P : List ℕ → Prop) (n : ℕ) (E : Edges) : Prop :=
  (∀ a b : Dot, a.1 < n → b.1 < n → o a.1 = o b.1 → (tips E).Adj a b → b = mate a) ∧
  (∀ a b c : Dot, a.1 < n → b.1 < n → c.1 < n → ¬ Tri (tips E) a b c) ∧
  (∀ k, 6 ≤ k → k ≤ n → ∀ a : Fin k → Dot, (∀ i, (a i).1 < n) →
    Function.Injective (fun i => o (a i).1) →
    (∀ i j, i ≠ j → Links (TrianglePattern.Single i j)
      {x | (tips E).Adj (a i) x} {x | (tips E).Adj (mate (a i)) x} (a j) (mate (a j))) →
    P (List.ofFn fun i => o (a i).1))

end VCSimpler.FO.TriangleGraph.Frame.Effective
