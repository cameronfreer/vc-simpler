module

public import VCSimpler.Overlap
public import VCSimpler.LimitingOffset

/-! # The next round on a directed family of finite covers -/

@[expose] public section

namespace VCSimpler.FO

variable {splitParts : Bool} [PartPolicy splitParts]
  {X I : Type} [DecidableEq X] [Preorder I]

/-- Index by all actual covers, ordered by inclusion. Only their top masks
and agreement along inclusions are needed for finite observation. -/
structure Covers (X I : Type) [DecidableEq X] [Preorder I] where
  chart : I → Piece X
  top : I → Finset X
  inside (i) : top i ⊆ (chart i).points
  agree {i j} : i ≤ j → (chart i).AgreeOn (chart j) (chart i).points
  trace {i j} : i ≤ j → top j ∩ (chart i).points = top i

namespace Covers

variable (s : Covers X I)

noncomputable abbrev grade (i : I) := (s.chart i).grade (s.top i)

noncomputable def row (i : I) (x : X) : ℕ∞ := ↑((s.chart i).row (s.top i) x)

noncomputable def b (x : X) : ℕ∞ := ⨆ i, s.row i x

def Legal (r : X → ℕ∞) := ∀ i, (s.chart i).lawful (s.top i) r

theorem grade_mono : Monotone s.grade := by
  intro i j le
  rw [grade,(s.agree le).grade (s.inside i),← s.trace le]
  exact (s.chart j).grade_restrict (s.agree le).right_closed _

theorem top_mono : Monotone s.top := by
  intro i j le
  rw [← s.trace le]
  exact Finset.inter_subset_left

theorem restrict_row {i j : I} (le : i ≤ j) :
    (s.chart i).lawful (s.top i) (s.row j) := by
  apply (s.agree le).symm.lawful (s.inside i)
  exact s.trace le ▸ (s.chart j).restrict_lawful (s.agree le).right_closed
    ((s.chart j).row_lawful (s.top j))

theorem row_mono : Monotone s.row := by
  intro i j le x
  by_cases hx : x ∈ (s.chart i).points
  · let y : (s.chart i).points := ⟨x,hx⟩
    unfold row
    rw [(s.chart i).row_on _ y]
    by_cases h : x ∈ s.top i
    · exact Tables.Lawful.row_le (s.restrict_row le) ((s.chart i).mem_cut (x := y) |>.mpr h)
    · rw [(s.chart i).tables.row_outside (mt ((s.chart i).mem_cut (x := y)).mp h)]
      simp
  · simp [row,Piece.row,hx]

variable [Nonempty I] [IsDirectedOrder I]

theorem legal_b : s.Legal s.b := by
  intro i
  apply Tables.lawful_of_finite_caps
  intro m
  obtain ⟨j,hj⟩ := Tables.finite_cap_attained s.row s.row_mono (s.top i) m
  obtain ⟨k,ik,jk⟩ := exists_ge_ge i j
  exact ⟨_,s.restrict_row ik,fun y hy => hj k jk y ((s.chart i).mem_cut.mp hy)⟩

/-- If one top point departs, the schedule is determined everywhere on the top. -/
theorem resolved {r : X → ℕ∞} (law : s.Legal r) (high : ∀ n, ∃ i, n < s.grade i)
    {i x} (hx : x ∈ s.top i) (finite : r x ≠ ⊤) {j y} (hy : y ∈ s.top j) :
    r y = s.b y := by
  suffices both : ∀ m : ℕ, min (r y) (m : ℕ∞) = min (s.b y) m by
    by_cases fy : r y = ⊤
    · by_cases fb : s.b y = ⊤
      · exact fy.trans fb.symm
      obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp fb
      have := both (k+1)
      rw [fy,← hk,min_eq_right le_top,min_eq_left (ENat.natCast_le_natCast.mpr (Nat.le_succ k))] at this
      exact False.elim ((Nat.succ_ne_self k) (ENat.natCast_inj.mp this))
    · obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp fy
      have eq := both (k+1)
      rw [← hk,min_eq_left (ENat.natCast_le_natCast.mpr (Nat.le_succ k))] at eq
      have lt : s.b y < ((k+1 : ℕ) : ℕ∞) := by
        by_contra! bad
        rw [min_eq_right bad] at eq
        exact (Nat.succ_ne_self k) (ENat.natCast_inj.mp eq.symm)
      exact hk.symm.trans (eq.trans (min_eq_left lt.le))
  intro m
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp finite
  obtain ⟨a,ha⟩ := Tables.finite_cap_attained s.row s.row_mono (s.top j) m
  obtain ⟨b,hb⟩ := high (max m n)
  obtain ⟨c,hc,hd⟩ := exists_ge_ge a b
  obtain ⟨d,he,hf⟩ := exists_ge_ge i j
  obtain ⟨k,hk,hl⟩ := exists_ge_ge c d
  have gt := hb.trans_le (s.grade_mono (hd.trans hk))
  have xk := s.top_mono (he.trans hl) hx
  have yk := s.top_mono (hf.trans hl) hy
  let u : (s.chart k).points := ⟨x,s.inside k xk⟩
  let v : (s.chart k).points := ⟨y,s.inside k yk⟩
  have lo : r x < (s.grade k : ℕ∞) := by
    rw [← hn]
    exact ENat.natCast_lt_natCast.mpr ((le_max_right ..).trans_lt gt)
  have eq : min (r y) (s.grade k : ℕ∞) = s.row k y := by
    unfold row
    rw [(s.chart k).row_on _ v]
    exact (s.chart k).tables.low_forces_row (law k) ((s.chart k).mem_cut (x := u) |>.mpr xk)
      lo v ((s.chart k).mem_cut (x := v) |>.mpr yk)
  have le : (m : ℕ∞) ≤ s.grade k :=
    ENat.natCast_le_natCast.mpr ((le_max_left ..).trans gt.le)
  calc
    _ = min (min (r y) (s.grade k : ℕ∞)) (m : ℕ∞) := by rw [min_assoc,min_eq_right le]
    _ = _ := by rw [eq]; exact ha k (hc.trans hk) y hy

omit [Nonempty I] [IsDirectedOrder I] in
/-- A finite upper bound attained on a cover through a low gives a determining root. -/
theorem determines {i x} (hx : x ∈ s.top i) (low : s.b x < s.grade i)
    (bound : ∀ j, s.grade j ≤ s.grade i) {j} (h : i ≤ j) :
    (s.chart j).minimal (s.top j) (s.chart i).points := by
  have lt := lt_of_le_of_lt (le_iSup (fun k => s.row k x) j) low
  have eq := le_antisymm (s.grade_mono h) (bound j)
  rw [eq] at lt
  apply (s.chart j).minimal_of_low (s.agree h).right_closed _ ((s.trace h).symm ▸ hx)
    (ENat.natCast_lt_natCast.mp lt)
  rw [s.trace h,← (s.agree h).grade (s.inside i)]
  exact eq

end Covers
end VCSimpler.FO
