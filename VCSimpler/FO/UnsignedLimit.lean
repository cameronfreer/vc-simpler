module

public import VCSimpler.FO.UnsignedLift
public import VCSimpler.LimitingOffset

/-! # The unsigned deletion rule on a directed family of finite remainders -/

@[expose] public section

namespace VCSimpler.FO.Unsigned

open Finset

variable {X I : Type} [DecidableEq X] [Preorder I]

noncomputable abbrev cut (B : Finset X) (r : X → ℕ∞) (t : ℕ) : Finset X :=
  Tables.threshold B r t

/-- The grade may be strictly greater than every row entry. -/
structure Round (X I : Type) [DecidableEq X] [Preorder I] where
  part : Finset X → Prop
  grade : Finset X → ℕ
  entry : Finset X → X → ℕ∞
  points : I → Finset X
  grows : Monotone points
  closed : ∀ i, part (points i)
  mono : Monotone (grade ∘ points)
  bound : ∀ i x, entry (points i) x ≤ (grade (points i) : ℕ∞)
  outside : ∀ i x, x ∉ points i → entry (points i) x = 0
  restrict : ∀ {i j}, i ≤ j → Legal part grade (fun B => cut B (entry B))
    (points i) (cut (points i) (entry (points j)))

namespace Round

variable (c : Round X I) {r : X → ℕ∞}
noncomputable abbrev row (B : Finset X) := cut B (c.entry B)
abbrev H (i : I) := c.grade (c.points i)
noncomputable def b (x : X) := ⨆ i, c.entry (c.points i) x

def Lawful (r : X → ℕ∞) :=
  ∀ i, Legal c.part c.grade c.row (c.points i) (cut (c.points i) r)

theorem row_le {i} (h : Legal c.part c.grade c.row (c.points i) (cut (c.points i) r))
    (x : X) : c.entry (c.points i) x ≤ r x := by
  by_cases hx : x ∈ c.points i
  · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp
      (lt_of_le_of_lt (c.bound i x) (ENat.natCast_lt_top _)).ne
    have le := c.bound i x
    rw [← ht] at le ⊢
    have hm : x ∈ cut (c.points i) r t := by
      rcases h.cap with e | e
      · rw [e t (ENat.natCast_le_natCast.mp le)]
        exact mem_filter.mpr ⟨hx,ht.le⟩
      · rw [e t (ENat.natCast_le_natCast.mp le)]
        exact hx
    exact (mem_filter.mp hm).2
  · rw [c.outside _ _ hx]
    exact zero_le

theorem row_mono : Monotone (c.entry ∘ c.points) :=
  fun _ _ h x => c.row_le (c.restrict h) x

theorem least (hr : c.Lawful r) : c.b ≤ r :=
  fun x => iSup_le fun i => c.row_le (hr i) x

variable [IsDirectedOrder I]

theorem legal_b : c.Lawful c.b := by
  intro i
  have approx (m : ℕ) : ∃ j, i ≤ j ∧ ∀ t ≤ m,
      cut (c.points i) c.b t = cut (c.points i) (c.entry (c.points j)) t := by
    let _ : Nonempty I := ⟨i⟩
    obtain ⟨j,hj⟩ := Tables.finite_cap_attained _ c.row_mono (c.points i) m
    obtain ⟨k,ik,jk⟩ := exists_ge_ge i j
    refine ⟨k,ik,fun t ht => ?_⟩
    have le : (t : ℕ∞) ≤ m := ENat.natCast_le_natCast.mpr ht
    exact ((Tables.threshold_cap le _ _).symm.trans
      ((Tables.threshold_congr (hj k jk) (t : ℕ∞)).trans (Tables.threshold_cap le _ _))).symm
  obtain ⟨j,ij,hj⟩ := approx (max 1 (c.H i))
  have h := c.restrict ij
  constructor
  · intro t ht
    rw [hj t (ht.trans (le_max_left ..)), h.positive t ht]
  · intro t
    obtain ⟨k,ik,hk⟩ := approx (t+1)
    rw [hk _ le_rfl, hk _ (Nat.le_succ t)]
    exact (c.restrict ik).nested t
  · rcases h.cap with d | d
    · exact Or.inl fun t ht => (hj _ (ht.trans (le_max_right ..))).trans (d t ht)
    · exact Or.inr fun t ht => (hj _ (ht.trans (le_max_right ..))).trans (d t ht)
  · rw [hj _ (le_max_right ..)]
    exact h.start
  · intro t ht
    obtain ⟨k,ik,hk⟩ := approx (t+1)
    rw [hk _ le_rfl, hk _ (Nat.le_succ t)]
    exact (c.restrict ik).step t ht

omit [IsDirectedOrder I] in
/-- A departure below the grade forces all comparisons through that grade. -/
theorem forced (hr : c.Lawful r) {x i} (hx : x ∈ c.points i)
    (early : r x < (c.H i : ℕ∞)) {y} (hy : y ∈ c.points i) {t : ℕ}
    (bound : t ≤ c.H i) (hit : (t : ℕ∞) ≤ r y) : (t : ℕ∞) ≤ c.entry (c.points i) y := by
  have low : cut (c.points i) r (c.H i) ≠ c.points i := by
    intro eq
    exact early.not_ge (mem_filter.mp (eq.symm ▸ hx : x ∈ cut (c.points i) r (c.H i))).2
  have mem : y ∈ cut (c.points i) r t := mem_filter.mpr ⟨hy,hit⟩
  rw [(hr i).cap_of_low low t bound] at mem
  exact (mem_filter.mp mem).2

theorem unique (hr : c.Lawful r) (high : ∀ m, ∃ i, m < c.H i)
    {x i} (hx : x ∈ c.points i) (fin : r x ≠ ⊤) {y j} (hy : y ∈ c.points j) :
    r y = c.b y := by
  refine le_antisymm (le_of_not_gt fun gap => ?_) (c.least hr y)
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp fin
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (gap.trans_le le_top).ne
  obtain ⟨a,ha⟩ := high (max n m)
  obtain ⟨d,di,dj⟩ := exists_ge_ge i j
  obtain ⟨k,ak,dk⟩ := exists_ge_ge a d
  have gt : max n m < c.H k := ha.trans_le (c.mono ak)
  have lo : r x < (c.H k : ℕ∞) := by
    rw [← hn]; exact ENat.natCast_lt_natCast.mpr (by omega)
  have highY : ((m+1 : ℕ) : ℕ∞) ≤ r y := by
    rw [Nat.cast_add,Nat.cast_one,hm]
    exact Order.add_one_le_of_lt gap
  have large := c.forced hr (c.grows (di.trans dk) hx) lo (c.grows (dj.trans dk) hy)
    (show m+1 ≤ c.H k by omega) highY
  have bad : ((m+1 : ℕ) : ℕ∞) ≤ c.b y := large.trans (le_iSup (fun t => c.entry (c.points t) y) k)
  rw [← hm] at bad
  exact Nat.not_succ_le_self _ (ENat.natCast_le_natCast.mp bad)

/-- The low-entry bit at a finite maximum can be read on any attaining block. -/
theorem bit {i} (attain : ∀ j, c.H j ≤ c.H i) {x j} (hx : x ∈ c.points j)
    (low : c.b x < (c.H i : ℕ∞)) : ∃ y ∈ c.points i, c.b y < (c.H i : ℕ∞) := by
  by_contra! all
  obtain ⟨k,ik,jk⟩ := exists_ge_ge i j
  have eq : c.H k = c.H i := le_antisymm (attain k) (c.mono ik)
  have fixed : cut (c.points k) c.b (c.H k) ∩ c.points i = c.points k ∩ c.points i := by
    ext y
    simp only [cut, Tables.threshold, mem_inter,mem_filter,eq]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, all y h.2⟩, h.2⟩⟩
  have e : c.points k ∩ c.points i = c.points i :=
    inter_eq_right.mpr (c.grows ik)
  have keep := (c.legal_b k).start.rigid (c.closed i) (c.closed k) (c.grows ik)
    (Subset.refl _) (by rw [e]; exact eq.symm) fixed
  have mem := c.grows jk hx
  rw [← keep] at mem
  have le : (c.H k : ℕ∞) ≤ c.b x := (mem_filter.mp mem).2
  exact low.not_ge (eq ▸ le)

end Round
end VCSimpler.FO.Unsigned
