module

public import VCSimpler.FO.FaceWeightStep

/-! # The one-vertex weight extension over a fixed original path

The ambient carrier includes the fresh vertex y, with provisional weights
on mixed pairs. The two closed pieces already have their own S4 laws.
There is no ambient S4 assumption. The construction keeps the same order
and all existing transfers, including the undefined outputs.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder

variable {M : Type} [lang.Structure M] {n : ℕ} [NeZero n] {k : ℕ}
  {path y : M} {original P : Set M} {I : Type}

/-- The source-level conclusion only needs the old diagram through n+1. -/
theorem one_vertex_at (birth : Births n path original) (tags : Tags n path original I)
    (o : OrderLaws M) (W : WeightLaws M) (typing : RowTyping M) (maps : MapLaws n M)
    (vy : Vertex (n-1) y) (fp : P.Finite) (old : Side (n+1) {x | x ≠ y})
    (req : Side k (insert y P)) (inside : Requested n k y P) :
    ∃ w : M → M, Bounds o n P P P w ∧ @WeightLaws M (model n y P w) ∧
      @MapWeightLaws n _ M (model n y P w) := by
  obtain ⟨w,H⟩ := birth.bounds tags o W typing maps fp
  exact ⟨w,H,H.weights vy W,H.mapWeights maps vy old req inside⟩

/-- S2 and the weight part of S4 at every level after installing the
mixed weights. The old pieces can be of arbitrary cardinality. -/
theorem one_vertex (birth : Births n path original) (tags : Tags n path original I)
    (o : OrderLaws M) (W : WeightLaws M) (typing : RowTyping M)
    (maps : ∀ m [NeZero m], MapLaws m M) (vy : Vertex (n-1) y) (fp : P.Finite)
    (old : ∀ m [NeZero m], Side (m+1) {x | x ≠ y})
    (req : Side k (insert y P)) (inside : Requested n k y P) :
    ∃ w : M → M, Bounds o n P P P w ∧ @WeightLaws M (model n y P w) ∧
      ∀ m [nz : NeZero m], @MapWeightLaws m nz M (model n y P w) := by
  obtain ⟨w,H,S2,S4⟩ := one_vertex_at birth tags o W typing (maps n) vy fp (old n) req inside
  refine ⟨w,H,S2,?_⟩
  intro m nz
  by_cases eq : m = n
  · subst m
    exact S4
  exact mapWeights_other o (maps m) vy (old m) eq P w

end VCSimpler.FO.Auxiliary.FaceWeight
