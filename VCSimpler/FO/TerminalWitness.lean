module

public import VCSimpler.FO.UnsignedTerminal

/-! # Uniqueness from an unlabelled block at the stopping ordinal -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.Terminal

open Finset UnsignedCode LinearLabels LinearLabels.Copy Union.Rounds
open scoped ENat

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  {s : System X} {t : System Y} {α : Ordinal.{0}}

private theorem attains_empty (p : BlockMatch s t) : p.Attains ∅ := by
  have zero (B : s.Block) : (s.round ∅).H B = 0 := by
    change s.data.grade (trace ∅ B.val) = 0
    simp [trace, s.data.empty]
  simp [BlockMatch.Attains, K, zero]

private theorem attains_unlabelled {n : ℕ} {A : Data (Fin n)} {f : Fin n ↪ X}
    (r : Realizes s (marks s α) A (fun _ => none) f)
    (k : s.K (s.remaining α) = (A.grade univ : ℕ∞)) :
    (s.data.grade (trace (s.remaining α) (univ.map f)) : ℕ∞) = s.K (s.remaining α) := by
  rw [k, ← rem_marks]
  simpa [last, rem] using congrArg (Nat.cast : ℕ → ℕ∞) (grade_last r).symm

variable [Countable X] [Countable Y] [Infinite X] [Infinite Y]

/-- At an exhausted stop the empty match attains both terminal grades. -/
theorem exhausted_iso (hs : s.IsHeight α) (ht : t.IsHeight α)
    (es : s.remaining α = ∅) (et : t.remaining α = ∅) : Nonempty (Iso s t) :=
  bounded_iso hs ht (BlockMatch.empty s t) (fun i => Fin.elim0 i)
    (by rw [es]; exact attains_empty _) (by rw [et]; exact attains_empty _)

/-- Two copies of the same unlabelled block determine the isomorphism type
when its grade attains the terminal bound on both sides. -/
theorem unlabelled_iso {n : ℕ} {A : Data (Fin n)}
    (hs : s.IsHeight α) (ht : t.IsHeight α)
    (ks : s.K (s.remaining α) = (A.grade univ : ℕ∞))
    (kt : t.K (t.remaining α) = (A.grade univ : ℕ∞))
    {f : Fin n ↪ X} {g : Fin n ↪ Y}
    (rf : Realizes s (marks s α) A (fun _ => none) f)
    (rg : Realizes t (marks t α) A (fun _ => none) g) : Nonempty (Iso s t) := by
  let p : BlockMatch s t := ⟨n, f, g, rf.closed,
    fun B => (rf.part B).symm.trans (rg.part B),
    fun B => (rg.grade B).trans (rf.grade B).symm,
    fun B x => (rg.row B x).trans (rf.row B x).symm⟩
  exact bounded_iso hs ht p (fun x => (rg.label x).trans (rf.label x).symm)
    (attains_unlabelled rf ks) (attains_unlabelled rg kt)

/-- A completely unlabelled cardinal block of size the terminal grade suffices. -/
theorem cardinalBlock_iso {k : ℕ} (hs : s.IsHeight α) (ht : t.IsHeight α)
    (ks : s.K (s.remaining α) = (k : ℕ∞)) (kt : t.K (t.remaining α) = (k : ℕ∞))
    {f : Fin k ↪ X} {g : Fin k ↪ Y}
    (rf : Realizes s (marks s α) (cardinalBlock k) (fun _ => none) f)
    (rg : Realizes t (marks t α) (cardinalBlock k) (fun _ => none) g) :
    Nonempty (Iso s t) :=
  unlabelled_iso hs ht (A := cardinalBlock k)
    (by simpa [cardinalBlock] using ks) (by simpa [cardinalBlock] using kt) rf rg

end VCSimpler.FO.Unsigned.System.Terminal
