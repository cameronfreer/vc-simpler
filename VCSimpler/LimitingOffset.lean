module

public import VCSimpler.Block

/-! # Finite tests of limiting offsets -/

public section

namespace VCSimpler.Tables

variable {splitParts : Prop} [policy : PartPolicy splitParts]

variable {α : Type} [DecidableEq α] [Fintype α] {p : Tables α}

/-- Finite capped observations of a directed supremum are already visible together
on one cover, and remain visible on every larger cover. -/
theorem finite_cap_attained {X : Type*} [DecidableEq X] {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (f : ι → X → ℕ∞) (hmono : Monotone f) (B : Finset X) (m : ℕ) :
    ∃ i, ∀ j ≥ i, ∀ x ∈ B, min (f j x) (m : ℕ∞) = min (⨆ a, f a x) (m : ℕ∞) := by
  have hit (x : X) : ∃ i, min (f i x) (m : ℕ∞) = min (⨆ j, f j x) (m : ℕ∞) := by
    have h : (⨆ i, min (f i x) (m : ℕ∞)) < ⊤ :=
      lt_of_le_of_lt (iSup_le fun i => min_le_right ..) (ENat.natCast_lt_top _)
    simpa only [← iSup_inf_eq] using ENat.exists_eq_iSup_of_lt_top h
  choose i hi using hit
  obtain ⟨a,ha⟩ := ((B.finite_toSet).image i).bddAbove
  refine ⟨a, fun j hj y hy => le_antisymm (min_le_min_right _ (le_iSup (fun t => f t y) j)) ?_⟩
  rw [← hi y]
  exact min_le_min_right _ (hmono ((ha (Set.mem_image_of_mem i hy)).trans hj) y)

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

end VCSimpler.Tables
