module

public import VCSimpler.FO.FaceTransportLift

/-! # A prefix-compatible lift with priority for one recorded round

The lift is defined on arbitrary schedules. Its correctness uses legality
of the input, but its dependency on finite prefixes does not. The only
look-ahead is to the cap at the common grade.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade FaceTransport
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


/-- Use the recorded mask when feasible and the least reduction for a
residual choice. This is the same rule used on predecessor ideals. -/
abbrev chooseNext (p : Data X) := nextMask p.part p.grade

theorem chooseNext_ok {U V F : Finset X} (e : ∃ W, Change p.part p.grade U W ∧ W ∩ A = V) :
    Change p.part p.grade U (chooseNext p A U V F) ∧ chooseNext p A U V F ∩ A = V :=
  nextMask_spec (fun W _ => p.grade_zero_iff W) e

def initial (p : Data X) (B A : Finset X) (r : Seq X) : Seq X :=
  if r (p.grade B) = B ∩ A then fun _ => B else p.cuts B

/-- The generic least lift specialized to one piece. -/
abbrev lift (p : Data X) := cellRun p

theorem lift_low (le : t ≤ p.grade B) : lift p B A u r t = initial p B A r t := by
  rw [lift,cellRun,run_low le,initial]
  split <;> rfl

theorem lift_same (p : Data X) (B A : Finset X) (u : Seq X) (le : p.grade B ≤ k)
    (e : Same k r s) : Same k (lift p B A u r) (lift p B A u s) :=
  run_same _ _ _ _ _ _ le e

theorem lift_initial (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (l : Legal p.part p.grade p.cuts (B ∩ A) r) :
    Legal p.part p.grade p.cuts B (initial p B A r) ∧
      Same (p.grade B) (restrictTo A (initial p B A r)) r := by
  unfold initial
  split
  next full =>
    refine ⟨⟨fun _ _ => rfl,fun _ => Subset.refl _,.inr fun _ _ => rfl,
      Change.refl _,fun _ _ => Change.refl _⟩,fun t ht => ?_⟩
    exact Subset.antisymm (full.ge.trans (l.subset ht)) (legal_sub l t)
  next low =>
    refine ⟨row_self cell cl b,?_⟩
    rw [cuts_tie cell cl b a eq]
    intro t ht
    exact (l.cap_of_low (by rwa [eq]) t (ht.trans eq.ge)).symm

theorem lift_legal (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (u : Seq X) (l : Legal p.part p.grade p.cuts (B ∩ A) r) :
    Legal p.part p.grade p.cuts B (lift p B A u r) ∧ restrictTo A (lift p B A u r) = r :=
  cell_legal cell cl b a eq u l

/-- Priority is exact when the input is the trace of the recorded schedule. -/
theorem lift_priority (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (l : Legal p.part p.grade p.cuts B u) :
    lift p B A u (restrictTo A u) = u :=
  cell_priority cell cl b a eq l

/-- Even partial agreement with the recorded root schedule suffices for
priority up to the cutoff, including steps with no change at the root. -/
theorem lift_priority_prefix (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (l : Legal p.part p.grade p.cuts B u) (le : p.grade B ≤ k)
    (tr : Same k r (restrictTo A u)) : Same k (lift p B A u r) u := by
  have same := lift_same p B A u le tr
  rwa [lift_priority cell cl b a eq l] at same

end
end VCSimpler.FO.Unsigned.SupportRow
