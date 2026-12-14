module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Card

/-! # Completing a provisional whole

The state may include a proof of any invariant of the old diagrams. The
relation on states need only be reflexive and transitive. Tasks are actual
missing copies, indexed by triggering parts and root identifications. -/

@[expose] public section

namespace VCSimpler.FO

variable {S R : Type*} [Preorder S]

structure Requests (S R : Type*) [Preorder S] where
  pending : S → Finset R
  size : R → ℕ
  attach (s : S) (e : R) : e ∈ pending s → ∃ t, s ≤ t ∧
    ∀ f ∈ pending t, size e ≤ size f → f ∈ pending s ∧ f ≠ e

namespace Requests

variable (p : Requests S R)

/-- Empty one size, without needing a bound on the number of smaller requests. -/
theorem sweep (n : ℕ) (s : S) (bound : ∀ e ∈ p.pending s, p.size e ≤ n) :
    ∃ t, s ≤ t ∧ ∀ f ∈ p.pending t, p.size f < n := by
  classical
  let level (a : S) := (p.pending a).filter fun e => n ≤ p.size e
  suffices go : ∀ k a, (level a).card ≤ k → (∀ e ∈ p.pending a, p.size e ≤ n) →
      ∃ t, a ≤ t ∧ ∀ f ∈ p.pending t, p.size f < n from
    go _ s le_rfl bound
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a hk ha
    by_cases live : (level a).Nonempty
    · obtain ⟨e,he⟩ := live
      have he' := (Finset.mem_filter.mp he).1
      obtain ⟨b,hab,hb⟩ := p.attach a e he'
      have sub : level b ⊂ level a := by
        constructor
        · intro f hf
          obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨(hb f hf ((ha e he').trans hn)).1,hn⟩
        · intro h
          exact (hb e (Finset.mem_filter.mp (h he)).1 le_rfl).2 rfl
      have small : ∀ f ∈ p.pending b, p.size f ≤ n := by
        intro f hf
        by_cases le : p.size f ≤ n
        · exact le
        · exact ha f (hb f hf ((ha e he').trans (le_of_not_ge le))).1
      obtain ⟨t,ht,done⟩ := ih _ (lt_of_lt_of_le (Finset.card_lt_card sub) hk) b le_rfl small
      exact ⟨t,hab.trans ht,done⟩
    · exact ⟨a,le_rfl,fun f hf => lt_of_not_ge fun h => live ⟨f,Finset.mem_filter.mpr ⟨hf,h⟩⟩⟩

theorem complete (s : S) : ∃ t, s ≤ t ∧ p.pending t = ∅ := by
  suffices go : ∀ n a, (∀ e ∈ p.pending a, p.size e < n) →
      ∃ t, a ≤ t ∧ p.pending t = ∅ from
    go ((p.pending s).sup p.size + 1) s fun _ h => Nat.lt_succ_of_le (Finset.le_sup h)
  intro n
  induction n with
  | zero =>
    intro a h
    exact ⟨a,le_rfl,Finset.eq_empty_iff_forall_notMem.mpr fun e he => Nat.not_lt_zero _ (h e he)⟩
  | succ n ih =>
    intro a h
    obtain ⟨b,hab,hb⟩ := p.sweep n a fun e he => Nat.le_of_lt_succ (h e he)
    obtain ⟨t,hbt,done⟩ := ih b hb
    exact ⟨t,hab.trans hbt,done⟩

end Requests
end VCSimpler.FO
