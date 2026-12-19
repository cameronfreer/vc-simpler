module

public import VCSimpler.FO.FaceCompletionParent

/-! # Completing and padding a finite face from a provisional boundary

`finish` starts with a labelled stage whose proper parts are admissible
and a placement of its pieces. The stage itself need not be admissible.
The output `c.block` uses the simultaneous grades and rows of §2.
`finish_bounded` synchronizes any family of bounded input size.
`Growth.parent` and `Built.fresh_parent` give the boundary trace statements.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}

open SupportGrade SupportRow
variable {X : Type} [DecidableEq X] {I H : Finset ℕ} {j : ℕ} {B C : Finset X}
  {f : Fin P.n ↪ X} {g : Fin Q.n ↪ X}


variable {T : Diagram ℕ X}

/-- Complete a provisional boundary and realize every attachment in the
original point coordinates. The numerical conclusions refer to the §2
assignment on both diagrams. -/
theorem finish [Infinite X] (b : Layout P f T I) (large : 1 < P.n) :
    ∃ Q, ∃ k : Keep P Q, ∃ g : Fin Q.n ↪ X, ∃ U : Diagram ℕ X, ∃ H,
      ∃ c : Layout Q g U H, Built k ∧ Growth b c k ∧ Admissible c.block ∧
        Labelled c.block Q.l ∧ (∀ i, c.block.grade (mask Q.l i) = b.block.grade (mask P.l i)) ∧
        (last P.l = ∅ → last Q.l = ∅) := by
  obtain ⟨Q,k,hist,adm⟩ := FaceCompletion.complete P large
  obtain ⟨g,eq⟩ := extend_coordinates k f
  obtain ⟨U,H,c,grow⟩ := hist.realize b eq
  exact ⟨Q,k,g,U,H,c,hist,grow,c.admissible adm,c.labelled,grow.grades,hist.departs⟩

/-- A common size strictly above the previous bound. The designated point
on each boundary supplies the label for every extra padding point. -/
theorem finish_bounded [Infinite X] {Z : Type} (family : Z → Stage J)
    (pos : ∀ z, Fin (family z).n ↪ X) (diagram : Z → Diagram ℕ X)
    (cells : Z → Finset ℕ) (layout : ∀ z, Layout (family z) (pos z) (diagram z) (cells z))
    (large : ∀ z, 1 < (family z).n) (x : ∀ z, Fin (family z).n)
    {N : ℕ} (le : ∀ z, (family z).n ≤ N) (prev : ℕ) :
    ∃ m > prev, ∀ z, ∃ Q, ∃ k : Keep (family z) Q, ∃ g : Fin Q.n ↪ X,
      ∃ U : Diagram ℕ X, ∃ H, ∃ c : Layout Q g U H, Q.n = m ∧
        Built k ∧ Growth (layout z) c k ∧ Admissible c.block ∧ Labelled c.block Q.l := by
  obtain ⟨m,gt,done⟩ := uniform_bounded family large x le prev
  refine ⟨m,gt,fun z => ?_⟩
  obtain ⟨Q,k,hist,adm,sz⟩ := done z
  obtain ⟨g,eq⟩ := extend_coordinates k (pos z)
  obtain ⟨U,H,c,grow⟩ := hist.realize (layout z) eq
  exact ⟨Q,k,g,U,H,c,sz,hist,grow,c.admissible adm,c.labelled⟩

/-- In a finite family take the largest boundary size. -/
theorem finish_uniform [Infinite X] {Z : Type} [Fintype Z] (family : Z → Stage J)
    (pos : ∀ z, Fin (family z).n ↪ X) (diagram : Z → Diagram ℕ X)
    (cells : Z → Finset ℕ) (layout : ∀ z, Layout (family z) (pos z) (diagram z) (cells z))
    (large : ∀ z, 1 < (family z).n) (x : ∀ z, Fin (family z).n) (prev : ℕ) :
    ∃ m > prev, ∀ z, ∃ Q, ∃ k : Keep (family z) Q, ∃ g : Fin Q.n ↪ X,
      ∃ U : Diagram ℕ X, ∃ H, ∃ c : Layout Q g U H, Q.n = m ∧
        Built k ∧ Growth (layout z) c k ∧ Admissible c.block ∧ Labelled c.block Q.l := by
  exact finish_bounded family pos diagram cells layout large x
    (N := univ.sup fun z => (family z).n)
    (fun z => le_sup (f := fun u => (family u).n) (mem_univ z)) prev

end
end VCSimpler.FO.Unsigned.FaceCompletion
