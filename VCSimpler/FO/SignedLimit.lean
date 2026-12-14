module

public import VCSimpler.FO.Signed
public import VCSimpler.LimitingOffset

/-! # Deletion at a cut, using only lawful restrictions of rows -/

@[expose] public section

namespace VCSimpler.FO.Signed

open Finset
attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X : Type} [DecidableEq X]

/-- A directed family of finite observations at a fixed cut. The restriction
hypothesis only concerns magnitudes, even if the signs are also known. -/
structure Cut (X I : Type) [DecidableEq X] [Preorder I] where
  carrier : I → Finset X
  chart (i : I) : Block (carrier i)
  mask (i : I) : Finset (carrier i)
  restrict {i j} (h : i ≤ j) : (chart i).tables.Lawful (mask i)
    (fun x => if hx : x.val ∈ carrier j then ((chart j).mag (mask j) ⟨x.val,hx⟩ : ℕ∞) else 0)

namespace Cut
variable {I : Type} [Preorder I] (c : Cut X I)

noncomputable def row (i : I) (x : X) : ℕ∞ :=
  if hx : x ∈ c.carrier i then ((c.chart i).mag (c.mask i) ⟨x,hx⟩ : ℕ∞) else 0

noncomputable abbrev grade (i : I) := (c.chart i).tables.grade (c.mask i)
noncomputable def b (x : X) := ⨆ i, c.row i x
def Present (i : I) (x : X) := ∃ y ∈ c.mask i, y.val = x
def Legal (r : X → ℕ∞) := ∀ i, (c.chart i).tables.Lawful (c.mask i) (fun x => r x)

@[simp] theorem row_val (i : I) (x : c.carrier i) :
    c.row i x = ((c.chart i).mag (c.mask i) x : ℕ∞) := by simp [row]

theorem row_le {i} {r : X → ℕ∞}
    (hr : (c.chart i).tables.Lawful (c.mask i) (fun x => r x)) (x : X) :
    c.row i x ≤ r x := by
  by_cases hx : x ∈ c.carrier i
  · let y : c.carrier i := ⟨x,hx⟩
    by_cases hy : y ∈ c.mask i
    · exact (c.row_val i y).le.trans (hr.row_le hy)
    · rw [show c.row i x = _ from c.row_val i y, (c.chart i).outside hy]
      simp
  · simp [row,hx]

theorem row_mono : Monotone c.row :=
  fun _ _ h x => c.row_le (r := c.row _) (c.restrict h) x

theorem least {r} (hr : c.Legal r) : c.b ≤ r :=
  fun x => iSup_le fun i => c.row_le (hr i) x

theorem present_iff {i x} : c.Present i x ↔ 0 < c.row i x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [row_val]
    exact_mod_cast (c.chart i).positive hy
  · intro pos
    unfold row at pos
    split at pos
    · rename_i h
      refine ⟨⟨x,h⟩, ?_, rfl⟩
      by_contra bad
      simp [(c.chart i).outside bad] at pos
    · exact (lt_irrefl _ pos).elim

theorem grade_mono : Monotone c.grade := by
  intro i j h
  refine Finset.sup_le fun x hx => ?_
  have le := c.row_mono h x.val
  obtain ⟨y,hy,eq⟩ := c.present_iff.mpr
    ((c.present_iff.mp (show c.Present i x.val from ⟨x,hx,rfl⟩)).trans_le le)
  rw [c.row_val i, ← eq, c.row_val j] at le
  exact (ENat.natCast_le_natCast.mp le).trans ((c.chart j).tables.row_le_grade hy)

variable [IsDirectedOrder I] [Nonempty I]

theorem legal_b : c.Legal c.b := by
  intro i
  apply Tables.lawful_of_finite_caps
  intro m
  obtain ⟨j,hj⟩ := Tables.finite_cap_attained c.row c.row_mono (c.carrier i) m
  obtain ⟨k,hi,hk⟩ := exists_ge_ge i j
  exact ⟨_,c.restrict hi,fun x _ => hj k hk x x.property⟩

omit [Nonempty I] in
/-- A strict gap b(y) < r(y) would be visible on just one cover above
both b(y) and the offset of a departing point. -/
theorem unique {r} (hr : c.Legal r) (high : ∀ m, ∃ i, m < c.grade i)
    {x i} (hx : c.Present i x) (fin : r x ≠ ⊤) {y j} (hy : c.Present j y) :
    r y = c.b y := by
  refine le_antisymm (le_of_not_gt fun gap => ?_) (c.least hr y)
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp fin
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (gap.trans_le le_top).ne
  obtain ⟨a,ha⟩ := high (max n m)
  obtain ⟨d,di,dj⟩ := exists_ge_ge i j
  obtain ⟨k,ak,dk⟩ := exists_ge_ge a d
  have gt := ha.trans_le (c.grade_mono ak)
  obtain ⟨u,hu,ue⟩ := c.present_iff.mpr
    ((c.present_iff.mp hx).trans_le (c.row_mono (di.trans dk) _))
  obtain ⟨v,hv,ve⟩ := c.present_iff.mpr
    ((c.present_iff.mp hy).trans_le (c.row_mono (dj.trans dk) _))
  have lo : r u < (c.grade k : ℕ∞) := by
    rw [ue, ← hn]
    exact ENat.natCast_lt_natCast.mpr ((le_max_left ..).trans_lt gt)
  have cap : min (r y) (c.grade k : ℕ∞) = c.row k y := by
    rw [← ve,c.row_val]
    exact (c.chart k).tables.low_forces_row (hr k) hu lo v hv
  have large : c.b y < (c.grade k : ℕ∞) := by
    rw [← hm]
    exact ENat.natCast_lt_natCast.mpr ((le_max_right ..).trans_lt gt)
  exact (lt_min gap large).not_ge (cap.le.trans (le_iSup (fun l => c.row l y) k))

end Cut
end VCSimpler.FO.Signed
