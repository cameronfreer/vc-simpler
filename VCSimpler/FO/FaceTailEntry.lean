module

public import VCSimpler.FO.FaceFamilyLabels

/-! # A lower bound for an entry on a surviving trace -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

variable {X J : Type} [DecidableEq X] [LinearOrder J]

/-- A departure at time one forces the row through the grade of the
common trace. A point with infinite time therefore attains that grade
on this trace, giving the same lower bound for its supremum on R. -/
theorem entry_large {s : System X} {l : X → Mark J} {R : Set X} {C : Finset X}
    {i : J} {x y : X} (h : s.Lawful (start l i) (fun x => time i (l x)))
    (part : s.data.part C) (traceEq : trace (start l i) C = trace R C)
    (hx : x ∈ trace R C) (hy : y ∈ trace R C)
    (early : time i (l y) = 1) (late : time i (l x) = ⊤)
    (size : 1 < s.data.grade (trace R C)) :
    (s.data.grade (trace R C) : ℕ∞) ≤ s.b R x := by
  have bound : s.entry (trace R C) x ≤ s.b R x :=
    le_iSup (fun D : s.Block => s.entry (trace R D.val) x) ⟨C,part⟩
  refine le_trans ?_ bound
  rw [← traceEq] at hx hy size ⊢
  have low : time i (l y) < (s.data.grade (trace (start l i) C) : ℕ∞) := by
    rw [early]
    exact_mod_cast size
  have high : (s.data.grade (trace (start l i) C) : ℕ∞) ≤ time i (l x) := by
    rw [late]
    exact le_top
  exact (s.round (start l i)).forced ((s.lawful_iff _ _).mp h) (i := ⟨C,part⟩)
    hy low hx le_rfl high

end VCSimpler.FO.Unsigned.System.LinearLabels
