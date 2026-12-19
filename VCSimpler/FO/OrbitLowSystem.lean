module

public import VCSimpler.FO.OrbitLowBlock
public import VCSimpler.FO.AttainingRow
public import VCSimpler.FO.UnsignedCopyJoin

/-! # Full entries at a low terminal stage

Amalgamate a finite model of the desired row with a block attaining the
terminal grade. Equal-grade copying places the amalgam over the old block.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System

open Finset LinearLabels LinearLabels.Copy Union.Rounds UnsignedCode
open scoped Classical ENat

variable {X : Type} [DecidableEq X] {s : System X} {α : Ordinal.{0}}

/-- A low entry at a stopping cut forces the grade there to be finite. -/
theorem IsHeight.finite_of_low (h : s.IsHeight α)
    (low : ∃ x ∈ s.remaining α, s.b (s.remaining α) x < s.K (s.remaining α)) :
    s.K (s.remaining α) ≠ ⊤ := by
  intro top
  obtain ⟨x, hx, lt⟩ := low
  exact h.1 ⟨top, x, hx, (lt.trans_eq top).ne⟩

variable [Infinite X]

/-- At a low terminal stage we can realize any labelled block of the same
terminal grade whose surviving row also contains a low entry. -/
theorem IsHeight.realize_low_block (h : s.IsHeight α)
    (low : ∃ x ∈ s.remaining α, s.b (s.remaining α) x < s.K (s.remaining α))
    {d : ℕ} {D : Data (Fin d)} {w : Fin d → Mark α.ToType}
    (ad : Admissible D) (lab : Labelled D w)
    (gd : (D.grade (last w) : ℕ∞) = s.K (s.remaining α)) (ld : EqualTerminal.Low D (last w)) :
    ∃ g : Fin d ↪ X, Realizes s (marks s α) D w g := by
  obtain ⟨i, att⟩ := s.exists_attaining_block (h.finite_of_low low)
  obtain ⟨f, hf⟩ := exists_enum i.val
  have closed : s.data.part (univ.map f) := hf.symm ▸ i.property
  let C := enumerate s.data f
  let v := marks s α ∘ f
  have r : Realizes s (marks s α) C v f := Realizes.of_enum s _ f closed
  have mask : (last v).map f = trace (s.remaining α) i.val := by
    refine (map_last r).trans ?_
    change trace (rem (marks s α)) (univ.map f) = _
    rw [rem_marks, hf]
  have grade : (C.grade (last v) : ℕ∞) = s.K (s.remaining α) := by
    rw [← r.grade, mask]
    exact att
  have lc : EqualTerminal.Low C (last v) := by
    obtain ⟨x, hx, lx⟩ := (low_iff_of_attaining i att).mp low
    rw [← mask] at hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    refine ⟨j, hj, ENat.natCast_lt_natCast.mp ?_⟩
    rw [grade, ← r.row, mask]
    exact lx
  obtain ⟨_, _, l, u, t, am, g⟩ := EqualTerminal.amalgamate_empty (s.admitted f closed)
    (labelled_marks s α f) ad lab (ENat.natCast_inj.mp (grade.trans gd.symm)) (iff_of_true lc ld)
  have root : Realizes s (marks s α) C (l ∘ u) f :=
    r.relabel fun x => (r.label x).trans (am.left x).symm
  have tie : Tie u l := by
    unfold Tie
    rw [show l ∘ u = v from funext am.left]
    exact g
  obtain ⟨_, hb, _⟩ := Copy.equal (prescribed _) (cut_of_active h.2) u am.admitted am.labelled
    (fun _ _ _ _ => Set.mem_univ _) root tie
  exact ⟨_, hb.restrict t am.right⟩

/-- If one permanent point has a low entry, some permanent point has entry
equal to the terminal grade. The system need only be infinite. -/
theorem IsHeight.exists_full_of_low (h : s.IsHeight α)
    (low : ∃ x ∈ s.remaining α, s.b (s.remaining α) x < s.K (s.remaining α)) :
    ∃ y ∈ s.remaining α, s.b (s.remaining α) y = s.K (s.remaining α) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (h.finite_of_low low)
  have two : 1 < n := by
    obtain ⟨x, hx, lt⟩ := low
    apply ENat.natCast_lt_natCast.mp
    rw [Nat.cast_one, hn]
    exact lt_of_le_of_lt (Order.one_le_iff_pos.mpr (s.b_positive hx)) lt
  let w : Fin n → Mark α.ToType := fun _ => none
  have blank : last w = univ := by simp [w, last]
  have gd : ((lowBlock n).grade (last w) : ℕ∞) = s.K (s.remaining α) := by
    rw [blank, lowBlock.grade, hn]
  obtain ⟨f, r⟩ := h.realize_low_block low (lowBlock.admissible n) (labelled_none _ _) gd
    (by rw [blank]; exact lowBlock.low two)
  obtain ⟨j, hj⟩ := lowBlock.full two
  let i : s.Block := ⟨univ.map f, r.closed⟩
  have mask : trace (s.remaining α) i.val = univ.map f := by
    rw [← rem_marks]
    exact (map_last r).symm.trans (by rw [blank])
  have att : ((s.round (s.remaining α)).H i : ℕ∞) = s.K (s.remaining α) := by
    change (s.data.grade (trace _ i.val) : ℕ∞) = _
    rw [mask, r.grade, lowBlock.grade, hn]
  have mem : f j ∈ trace (s.remaining α) i.val := by
    rw [mask]
    exact mem_map_of_mem f (mem_univ _)
  refine ⟨f j, (mem_trace.mp mem).2, (b_eq_of_attaining i att mem).trans ?_⟩
  change (s.data.row (trace _ i.val) (f j) : ℕ∞) = _
  rw [mask, r.row, hj, hn]

end VCSimpler.FO.Unsigned.System
