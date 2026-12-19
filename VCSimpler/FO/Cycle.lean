module

public import Mathlib.Order.RelIso.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Operations

/-! Rigid directed patterns for coding signed relations, indexed from zero. -/

@[expose] public section

namespace VCSimpler.FO.Cycle

/-- Omit loops and the reverses of the path and its shortcut. -/
def arc (k : ℕ) (i j : Fin k) : Prop :=
  i ≠ j ∧ ¬ (j.val + 1 = i.val ∨ (j.val = 0 ∧ i.val + 1 = k))

variable {k m : ℕ}

/-- A copy determines both the length and every displayed index. -/
theorem rigid (hk : 4 ≤ k) (f : arc k ↪r arc m) :
    k = m ∧ ∀ i, (f i).val = i.val := by
  have single (i j : Fin k) (h : i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val + 1 = k)) :
      (f i).val + 1 = (f j).val ∨ ((f i).val = 0 ∧ (f j).val + 1 = m) := by
    have a := (f.map_rel_iff (a := j) (b := i))
    have b := (f.map_rel_iff (a := i) (b := j))
    unfold arc at a b
    omega
  let z : Fin k := ⟨0, by omega⟩
  let u : Fin k := ⟨1, by omega⟩
  let v : Fin k := ⟨2, by omega⟩
  let t : Fin k := ⟨k - 1, by omega⟩
  have ends : (f z).val = 0 ∧ (f t).val + 1 = m := by
    have hzu := single z u (.inl rfl)
    have huv := single u v (.inl rfl)
    have hzt := single z t (.inr ⟨rfl, by simp only [t]; omega⟩)
    have hut : f u ≠ f t := f.injective.ne (by simp only [u, t, ne_eq, Fin.mk.injEq]; omega)
    omega
  have fixed (i : Fin k) : (f i).val = i.val := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => exact ends.1
    | succ i ih =>
      let j : Fin k := ⟨i, by omega⟩
      let l : Fin k := ⟨i + 1, hi⟩
      have hj : (f j).val = i := ih j.isLt
      have h := single j l (.inl rfl)
      change (f l).val = i + 1
      have hlt : f l = f t → i + 1 = k - 1 := fun e => congrArg Fin.val (f.injective e)
      omega
  have ht : (f t).val = k - 1 := fixed t
  exact ⟨by omega, fixed⟩

/-- In an arbitrary directed graph a copy cannot meet both ends of a gap. -/
theorem no_cross {α : Type*} {G : α → α → Prop} (f : arc k ↪r G)
    {x y : α} (hne : x ≠ y) (hxy : ¬ G x y) (hyx : ¬ G y x) :
    ¬ (x ∈ Set.range f ∧ y ∈ Set.range f) := by
  rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  have a := mt f.map_rel_iff.mpr hxy
  have b := mt f.map_rel_iff.mpr hyx
  have hij : i ≠ j := fun e => hne (congrArg f e)
  unfold arc at a b
  omega

end VCSimpler.FO.Cycle
