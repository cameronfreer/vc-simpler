module

public import VCSimpler.Block

/-! # Finite tests of limiting offsets (v146, Receiving successors) -/

public section

namespace VCSimpler.Tables

variable {α : Type} [DecidableEq α] [Fintype α] {p : Tables α}

private theorem cap_attained {ι : Type*} [Nonempty ι] (f : ι → ℕ∞) (m : ℕ) :
    ∃ i, min (f i) (m : ℕ∞) = min (⨆ j, f j) (m : ℕ∞) := by
  rcases eq_or_lt_of_le (le_top : (⨆ j, f j) ≤ ⊤) with ht | ht
  · obtain ⟨i, hi⟩ := (iSup_eq_top.mp ht) (m : ℕ∞) (by simp)
    exact ⟨i, by simp [ht, min_eq_right hi.le]⟩
  · obtain ⟨i, hi⟩ := ENat.exists_eq_iSup_of_lt_top ht
    exact ⟨i, by rw [hi]⟩


/-- Finite capped observations of a directed supremum are already visible together
on one cover, and remain visible on every larger cover. -/
theorem finite_cap_attained {X : Type*} [DecidableEq X] {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (f : ι → X → ℕ∞) (hmono : Monotone f) (B : Finset X) (m : ℕ) :
    ∃ i, ∀ j ≥ i, ∀ x ∈ B, min (f j x) (m : ℕ∞) = min (⨆ a, f a x) (m : ℕ∞) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary _, by simp⟩
  | insert x B _ ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨a, ha⟩ := cap_attained (fun i => f i x) m
    obtain ⟨c, hac, hbc⟩ := exists_ge_ge a b
    refine ⟨c, fun j hj y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · refine le_antisymm (min_le_min_right _ (le_iSup (fun t => f t y) j)) ?_
      rw [← ha]
      exact min_le_min_right _ (hmono (hac.trans hj) y)
    · exact hb j (hbc.trans hj) y hy

/-- The next-block conditions are closed under finite-cap agreement. -/
theorem lawful_of_finite_caps {B : Finset α} {r : α → ℕ∞}
    (approx : ∀ m : ℕ, ∃ s, p.Lawful B s ∧ ∀ x ∈ B, min (s x) (m : ℕ∞) = min (r x) m) :
    p.Lawful B r := by
  have cuts {s : α → ℕ∞} {m : ℕ} (eq : ∀ x ∈ B, min (s x) (m : ℕ∞) = min (r x) m)
      {n : ℕ} (hn : n ≤ m) : threshold B s n = threshold B r n := by
    have hn' : (n : ℕ∞) ≤ m := by exact_mod_cast hn
    rw [← threshold_cap hn' B s, threshold_congr eq, threshold_cap hn']
  obtain ⟨s, hs, he⟩ := approx (p.grade B)
  constructor
  · rcases hs.cap with hl | hu
    · exact Or.inl fun x hx => (he x hx).symm.trans (hl x hx)
    · exact Or.inr fun x hx => (he x hx).symm.trans (hu x hx)
  · rw [← cuts he le_rfl]
    exact hs.start
  · intro n hn
    obtain ⟨s, hs, he⟩ := approx (n+1)
    rw [← cuts he le_rfl, ← cuts he (Nat.le_succ n)]
    exact hs.step n hn

theorem lawful_iSup {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {B : Finset α} (f : ι → α → ℕ∞) (hmono : Monotone f)
    (hl : ∀ i, p.Lawful B (f i)) : p.Lawful B (fun x => ⨆ i, f i x) := by
  apply lawful_of_finite_caps
  intro m
  obtain ⟨i, hi⟩ := finite_cap_attained f hmono B m
  exact ⟨f i, hl i, hi i le_rfl⟩

end VCSimpler.Tables
