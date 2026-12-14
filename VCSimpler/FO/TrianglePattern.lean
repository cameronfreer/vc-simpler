module

public import Mathlib.Data.Fin.Basic

/-! # Rigidity of the single pairs in a triangle test

Positions are zero-based. Only preservation of single pairs is required.
The cycle argument follows the propagation proof in FO.Colour. -/

@[expose] public section

namespace VCSimpler.FO.TrianglePattern

variable {k m : ℕ}

/-- Adjacency on the cycle of length k - 3, before imposing the vertex bounds. -/
def Along (k i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 4 = k) ∨ (j = 0 ∧ i + 4 = k)

/-- A short tail at 0 and a two-edge tail at 1. -/
def Pendant (k i j : ℕ) : Prop :=
  (i = 0 ∧ j + 3 = k) ∨ (i = 1 ∧ j + 2 = k) ∨ (i + 2 = k ∧ j + 1 = k)

def Adj (k i j : ℕ) : Prop :=
  (i + 3 < k ∧ j + 3 < k ∧ Along k i j) ∨ Pendant k i j ∨ Pendant k j i

instance (k i j : ℕ) : Decidable (Adj k i j) := by
  unfold Adj Along Pendant
  infer_instance

theorem adj_symm {i j : ℕ} (h : Adj k i j) : Adj k j i := by
  unfold Adj Along at *
  tauto

/-- Single pairs. The remaining distinct pairs are double. -/
def Single (i j : Fin k) : Prop := Adj k i j

def Preserves (f : Fin k → Fin m) : Prop :=
  Function.Injective f ∧ ∀ i j, Single i j → Single (f i) (f j)

private theorem cycle_neighbors (hk : 6 ≤ k) (i : Fin k) (hi : i.val + 3 < k) :
    ∃ a b : Fin k, a.val + 3 < k ∧ b.val + 3 < k ∧ a ≠ b ∧ i ≠ a ∧ i ≠ b ∧
      Adj k i a ∧ Adj k i b := by
  have aux (x y : ℕ) (hx : x + 3 < k) (hy : y + 3 < k)
      (ne : x ≠ y) (ix : i.val ≠ x) (iy : i.val ≠ y)
      (ex : Along k i x) (ey : Along k i y) :
      ∃ a b : Fin k, a.val + 3 < k ∧ b.val + 3 < k ∧ a ≠ b ∧ i ≠ a ∧ i ≠ b ∧
        Adj k i a ∧ Adj k i b :=
    ⟨⟨x, by omega⟩, ⟨y, by omega⟩, hx, hy,
      fun e => ne (congrArg Fin.val e), fun e => ix (congrArg Fin.val e),
      fun e => iy (congrArg Fin.val e),
      .inl ⟨hi, hx, ex⟩, .inl ⟨hi, hy, ey⟩⟩
  by_cases z : i.val = 0
  · apply aux (k - 4) 1 <;> (try unfold Along) <;> omega
  by_cases last : i.val + 4 = k
  · apply aux (i.val - 1) 0 <;> (try unfold Along) <;> omega
  apply aux (i.val - 1) (i.val + 1) <;> (try unfold Along) <;> omega

private theorem nonleaf {i a b : ℕ} (hm : 6 ≤ m)
    (ha : Adj m i a) (hb : Adj m i b) (ne : a ≠ b) :
    i + 3 < m ∨ i + 2 = m := by
  unfold Adj Pendant at *
  omega

private theorem maps_nonleaf (hk : 6 ≤ k) (hm : 6 ≤ m) {f : Fin k → Fin m}
    (hf : Preserves f) (i : Fin k) (hi : i.val + 3 < k) :
    (f i).val + 3 < m ∨ (f i).val + 2 = m := by
  obtain ⟨a, b, _, _, ab, _, _, ea, eb⟩ := cycle_neighbors hk i hi
  exact nonleaf hm (hf.2 i a ea) (hf.2 i b eb) (fun e => hf.1.ne ab (Fin.ext e))

private theorem cycle_map (hk : 6 ≤ k) (hm : 6 ≤ m) {f : Fin k → Fin m}
    (hf : Preserves f) (i : Fin k) (hi : i.val + 3 < k) :
    (f i).val + 3 < m := by
  refine (maps_nonleaf hk hm hf i hi).resolve_right ?_
  intro mid
  obtain ⟨a, b, ha, hb, ab, _, _, ea, eb⟩ := cycle_neighbors hk i hi
  have forced (j : Fin k) (hj : j.val + 3 < k) (e : Adj k i j) : (f j).val = 1 := by
    have h := maps_nonleaf hk hm hf j hj
    have edge : Adj m (f i) (f j) := hf.2 i j e
    unfold Adj Pendant at edge
    omega
  exact hf.1.ne ab (Fin.ext ((forced a ha ea).trans (forced b hb eb).symm))

private theorem along_map (hk : 6 ≤ k) (hm : 6 ≤ m) {f : Fin k → Fin m}
    (hf : Preserves f) (i j : Fin k) (hi : i.val + 3 < k) (hj : j.val + 3 < k)
    (e : Along k i j) : Along m (f i) (f j) := by
  have a := cycle_map hk hm hf i hi
  have b := cycle_map hk hm hf j hj
  have h : Adj m (f i) (f j) := hf.2 i j (.inl ⟨hi, hj, e⟩)
  rcases h with h | h | h
  · exact h.2.2
  · unfold Pendant at h; omega
  · unfold Pendant at h; omega

/-- The two cycle neighbours already exhaust the available cycle edges. -/
private theorem no_third {i a b c : ℕ} (hm : 6 ≤ m)
    (ha : a + 3 < m) (hb : b + 3 < m) (hc : c + 3 < m)
    (ea : Along m i a) (eb : Along m i b) (ec : Along m i c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  unfold Along at *
  omega

private theorem attachment (hk : 6 ≤ k) (hm : 6 ≤ m) {f : Fin k → Fin m}
    (hf : Preserves f) (i c : Fin k) (hi : i.val + 3 < k) (hc : k ≤ c.val + 3)
    (e : Pendant k i c) :
    ((f i).val = 0 ∧ (f c).val + 3 = m) ∨ ((f i).val = 1 ∧ (f c).val + 2 = m) := by
  obtain ⟨a, b, ha, hb, ab, _, _, ea, eb⟩ := cycle_neighbors hk i hi
  have fi := cycle_map hk hm hf i hi
  have fa := cycle_map hk hm hf a ha
  have fb := cycle_map hk hm hf b hb
  have ne {x y : Fin k} (h : x ≠ y) : (f x).val ≠ (f y).val :=
    fun eq => hf.1.ne h (Fin.ext eq)
  have fc : Adj m (f i) (f c) := hf.2 i c (.inr (.inl e))
  rcases fc with ⟨_, small, edge⟩ | h | h
  · have get (j : Fin k) (hj : (f j).val + 3 < m) (ej : Adj k i j) :
        Along m (f i) (f j) := by
      have ej' : Adj m (f i) (f j) := hf.2 i j ej
      rcases ej' with t | t | t
      · exact t.2.2
      · unfold Pendant at t; omega
      · unfold Pendant at t; omega
    exact (no_third hm fa fb small (get a fa ea) (get b fb eb) edge
      (ne ab) (ne (by omega)) (ne (by omega))).elim
  · unfold Pendant at h; omega
  · unfold Pendant at h; omega

/-- The middle of the long tail cannot map to a leaf. This fixes both
attachments and all three off-cycle positions relative to the target size. -/
private theorem anchors (hk : 6 ≤ k) (hm : 6 ≤ m) {f : Fin k → Fin m}
    (hf : Preserves f) (z u a b c : Fin k)
    (hz : z.val = 0) (hu : u.val = 1) (ha : a.val + 3 = k)
    (hb : b.val + 2 = k) (hc : c.val + 1 = k) :
    (f z).val = 0 ∧ (f u).val = 1 ∧ (f a).val + 3 = m ∧
      (f b).val + 2 = m ∧ (f c).val + 1 = m := by
  have short := attachment hk hm hf z a (by omega) (by omega) (.inl ⟨hz, ha⟩)
  have long := attachment hk hm hf u b (by omega) (by omega) (.inr (.inl ⟨hu, hb⟩))
  have bu : Adj m (f b) (f u) := hf.2 b u (.inr (.inr (.inr (.inl ⟨hu, hb⟩))))
  have bc : Adj m (f b) (f c) := hf.2 b c (.inr (.inl (.inr (.inr ⟨hb, hc⟩))))
  have uc : f u ≠ f c := hf.1.ne (by omega)
  have zu : f z ≠ f u := hf.1.ne (by omega)
  have mid := nonleaf hm bu bc (fun eq => uc (Fin.ext eq))
  unfold Adj Pendant at bc
  omega

/-- An injective map preserving just the single pairs fixes the entire order
and the size, including when the cycle is a triangle. -/
theorem rigid (hk : 6 ≤ k) (hm : 6 ≤ m) {f : Fin k → Fin m}
    (hf : Preserves f) : k = m ∧ ∀ i, (f i).val = i.val := by
  let z : Fin k := ⟨0, by omega⟩
  let u : Fin k := ⟨1, by omega⟩
  let short : Fin k := ⟨k - 3, by omega⟩
  let mid : Fin k := ⟨k - 2, by omega⟩
  let last : Fin k := ⟨k - 1, by omega⟩
  obtain ⟨hz, hu, hs, hm', hl⟩ := anchors hk hm hf z u short mid last rfl rfl
    (Nat.sub_add_cancel (by omega)) (Nat.sub_add_cancel (by omega)) (Nat.sub_add_cancel (by omega))
  have edge (i j : Fin k) (hi : i.val + 3 < k) (hj : j.val + 3 < k)
      (e : Along k i j) := along_map hk hm hf i j hi hj e
  have fixed (i : Fin k) (hi : i.val + 3 < k) : (f i).val = i.val := by
    obtain ⟨i, hi'⟩ := i
    change i + 3 < k at hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      match i with
      | 0 => exact hz
      | 1 => exact hu
      | n + 2 =>
        let a : Fin k := ⟨n, by omega⟩
        let b : Fin k := ⟨n + 1, by omega⟩
        let c : Fin k := ⟨n + 2, hi'⟩
        have ha : (f a).val = n := ih n (by omega) a.isLt (by omega)
        have hb : (f b).val = n + 1 := ih (n + 1) (by omega) b.isLt (by omega)
        have e := edge b c (by simp only [b]; omega) hi (.inl rfl)
        have hca : f c ≠ f a := hf.1.ne (by simp [c, a])
        have hcz : f c ≠ f z := hf.1.ne (by simp [c, z])
        change (f c).val = n + 2
        unfold Along at e
        omega
  let t : Fin k := ⟨k - 4, by omega⟩
  have ht : (f t).val = k - 4 := fixed t (by simp only [t]; omega)
  have close := edge z t (by simp only [z]; omega) (by simp only [t]; omega)
    (.inr (.inr (.inl ⟨rfl, Nat.sub_add_cancel (by omega)⟩)))
  have eq : k = m := by unfold Along at close; omega
  refine ⟨eq, fun i => ?_⟩
  by_cases h : i.val + 3 < k
  · exact fixed i h
  have cases : i = short ∨ i = mid ∨ i = last := by
    simp only [Fin.ext_iff, short, mid, last]
    omega
  have vs : short.val = k - 3 := rfl
  have vm : mid.val = k - 2 := rfl
  have vl : last.val = k - 1 := rfl
  rcases cases with rfl | rfl | rfl <;> omega

/-- In particular a different test length cannot occur inside this witness. -/
theorem noncontainment (hk : 6 ≤ k) (hm : 6 ≤ m) (hne : k ≠ m) :
    ¬ ∃ f : Fin k → Fin m, Preserves f := by
  rintro ⟨f, hf⟩
  exact hne (rigid hk hm hf).1

/-- A subset supporting a test must be the whole set of positions. -/
theorem surjective (hk : 6 ≤ k) (hm : 6 ≤ m) {f : Fin k → Fin m}
    (hf : Preserves f) : Function.Surjective f := by
  obtain ⟨rfl, fixed⟩ := rigid hk hm hf
  exact fun i => ⟨i, Fin.ext (fixed i)⟩

end VCSimpler.FO.TrianglePattern
