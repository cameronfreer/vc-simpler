module
public import VCSimpler.FO.WidePresentation

/-! # Fixed vertices for distinguishing tips in wide presentations -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

abbrev Slots (Y : Type) := ℕ × Y
structure Markers (Y : Type) where
  atRow : Bool → Dot (Slots Y) → ℕ → Y
  rank : Y → ℕ
  high : ∀ b a n, n < rank (atRow b a n)
  unique : ∀ {b a n c d m}, atRow b a n = atRow c d m → a = d
  side : Y → Option Bool
  side_row : ∀ b a n, side (atRow b a n) = some b
def MarkerCodes (Y : Type) [Uncountable Y] :=
  ∃ (B : Set Y → SimpleGraph Y) (M : Set Y → Markers Y),
    (∀ s a b, (B s).Adj a b → ((M s).side a).isSome ≠ ((M s).side b).isSome) ∧
    (∀ s (a : Y), ∃ A C : Set Y, a ∈ A ∧ ¬ A.Countable ∧ ¬ C.Countable ∧
      ∀ x ∈ A, ∀ y ∈ C, (B s).Adj x y) ∧
    (∀ s t, Nonempty (B s ≃g B t) → s = t) ∧
    (∀ s (e : B s ≃g B s) b a n, e ((M s).atRow b a n) = (M s).atRow b a n) ∧
    ∀ s y b a n, (M s).rank y ≤ n → ¬ (B s).Adj y ((M s).atRow b a n)

end VCSimpler.FO.TriangleGraph.Wide
