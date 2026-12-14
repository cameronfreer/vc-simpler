module

public import Mathlib.Data.Set.Basic

/-! # A local obstruction to identifying the two sorts of primes

No order on masks, maximum rule or third profile law is an input. The
square is only required for two copies of a single minimal extension
and the two choices of departure row used in the proof.
-/

@[expose] public section

namespace VCSimpler.RowCost

variable {X Y G : Type*} [LinearOrder G]

/-- One copy retains its least row. On the other copy all departures
take place at the grade. A low forces the same cap on both images. -/
theorem diagonal {k : G} {row : X → G}
    (bounded : ∀ x, row x ≤ k)
    {left right : X → Y} {joint actual : Y → G}
    (inheritRow : ∀ x, joint (left x) = row x)
    (flat : ∀ x, actual (left x) = k)
    (least : ∀ x, actual (right x) = row x)
    (force : ∀ y, actual y < k → ∀ z, min (actual z) k = joint z) :
    ∀ x, row x = k := by
  intro x
  by_contra ne
  have low := lt_of_le_of_ne (bounded x) ne
  have eq := force (right x) (by rw [least]; exact low) (left x)
  rw [flat, min_self, inheritRow] at eq
  exact ne eq.symm

/-- The exact local extension condition needed by the argument. Only
two prescriptions, agreeing on V, need an amalgam. -/
def DoubleOver (V : Set X) (k : G) (row : X → G) : Prop :=
  (∀ x ∈ V, row x = k) →
    ∃ (Y : Type) (left right : X → Y) (joint actual : Y → G),
      (∀ x ∈ V, left x = right x) ∧ (∀ x, joint (left x) = row x) ∧
      (∀ x, actual (left x) = k) ∧ (∀ x, actual (right x) = row x) ∧
      ∀ y, actual y < k → ∀ z, min (actual z) k = joint z

theorem low_on_trace {k : G} {row : X → G} {V : Set X}
    (bounded : ∀ x, row x ≤ k) (square : DoubleOver V k row)
    (low : ∃ x, row x < k) : ∃ x ∈ V, row x < k := by
  by_contra h
  have flat : ∀ x ∈ V, row x = k :=
    fun x hx => le_antisymm (bounded x) (le_of_not_gt fun lt => h ⟨x,hx,lt⟩)
  obtain ⟨_,_,_,_,_,_,i,a,b,f⟩ := square flat
  obtain ⟨x,hx⟩ := low
  exact hx.ne (diagonal bounded i a b f x)

end VCSimpler.RowCost
