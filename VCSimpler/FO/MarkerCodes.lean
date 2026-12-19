module

public import VCSimpler.FO.Markers
import VCSimpler.FO.BicliqueCodes
import Mathlib.Order.Prod.Lex.Basic

/-! # Biclique codes with fixed rows for every tip

Use height zero for the subset code. At height `n + 1`, reserve a singleton
row for each pair of a bit and a tip. Lexicographic order ensures that every
column adjacent to such a row has height at least `n + 1`.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal

private abbrev Tag (Y : Type) := Y ⊕ (Bool × Dot (Slots Y))
private abbrev Index (Y : Type) := ℕ ×ₗ Tag Y

private theorem size_index (Y : Type) [Infinite Y] : #(Index Y) = #Y := by
  have h := aleph0_le_mk Y
  have hb : #Bool ≤ #Y := mk_le_aleph0.trans h
  change #(ℕ × Tag Y) = #Y
  simp only [Tag, Dot, Slots, mk_prod, mk_sum, lift_id, mk_nat, aleph0_mul_mk_eq,
    mul_eq_left h hb (mk_ne_zero Bool), mul_eq_right h hb (mk_ne_zero Bool), add_eq_self h]

/-- Code subsets on the original carrier while fixing arbitrarily high rows
of both labels for each tip. -/
theorem marker_codes (Y : Type) [Uncountable Y] : MarkerCodes Y := by
  obtain ⟨order, wf⟩ := exists_wellFoundedLT (Tag Y)
  obtain ⟨d⟩ := Cardinal.eq.mp (size_index Y).symm
  have : Uncountable (Index Y) := d.injective.uncountable
  let color (i : Index Y) := (ofLex i).2.elim (fun _ => false) Prod.fst
  obtain ⟨G, label, point, rank, diff, dense, sep, lab, level, fixed, bound⟩ :=
    BicliqueCodes.with_rows d color (fun i => (ofLex i).1) Prod.Lex.monotone_fst_ofLex
  let base (y : Y) : Index Y := toLex (0, .inl y)
  have inj : Function.Injective base := fun _ _ h =>
    Sum.inl.inj (congrArg (fun i : Index Y => (ofLex i).2) h)
  let code (s : Set Y) := base '' s
  let mark (b : Bool) (a : Dot (Slots Y)) (n : ℕ) : Index Y := toLex (n + 1, .inr (b, a))
  let M (s : Set Y) : Markers Y := {
    atRow b a n := point (code s) (mark b a n)
    rank := rank (code s)
    high := by
      intro b a n
      rw [level]
      exact Nat.lt_succ_self n
    unique := by
      intro b a n c a' m h
      have eq := (point (code s)).injective h
      exact congrArg Prod.snd (Sum.inr.inj (congrArg (fun i : Index Y => (ofLex i).2) eq))
    side := label (code s)
    side_row b a n := lab (code s) (mark b a n) }
  refine ⟨fun s => G (code s), M, fun s => diff (code s), fun s => dense (code s), ?_, ?_, ?_⟩
  · exact fun s t h => (Set.image_eq_image inj).mp (sep (code s) (code t) h)
  · intro s e b a n
    apply fixed (code s) e (mark b a n)
    rintro ⟨y, _, h⟩
    exact Nat.succ_ne_zero n (congrArg (fun i : Index Y => (ofLex i).1) h.symm)
  · intro s y b a n le edge
    exact (Nat.lt_succ_self n).not_ge ((bound (code s) y (mark b a n) edge).trans le)

end VCSimpler.FO.TriangleGraph.Wide
