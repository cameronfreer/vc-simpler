module

public import VCSimpler.FO.UnsignedAtlas

/-! # Exhausting an unsigned system at the sizes allowed by the levels

First enlarge by one requested point at each stage, taking any finite
cover. At time i use the latest of the first i covers that fits. This
allows arbitrarily large jumps in the size of a cover.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open Finset

variable (s : Unsigned.System ℕ)

/-- The delay still leaves every point in some block. -/
theorem slowCover :
    ∃ C : ℕ → Finset ℕ, C 0 = ∅ ∧ (∀ i, (C i).card ≤ i) ∧
      (∀ i, s.data.part (C i)) ∧ (∀ x, ∃ i, x ∈ C i) ∧ Monotone C := by
  choose cover part sub using s.cover
  let D : ℕ → Finset ℕ := Nat.rec ∅ fun i A => cover (insert i A)
  have grow : Monotone D := monotone_nat_of_le_succ fun i =>
    (subset_insert i (D i)).trans (sub _)
  have closed (i) : s.data.part (D i) := by
    cases i with
    | zero => exact s.empty
    | succ i => exact part (insert i (D i))
  let t (i : ℕ) := Nat.findGreatest (fun j => (D j).card ≤ i) i
  have fits (i) : (D (t i)).card ≤ i :=
    Nat.findGreatest_spec (P := fun j => (D j).card ≤ i) (Nat.zero_le i)
      (show (∅ : Finset ℕ).card ≤ i from Nat.zero_le _)
  have inc : Monotone t := fun _ _ h => Nat.findGreatest_mono (fun _ hj => hj.trans h) h
  refine ⟨D ∘ t,rfl,fits,fun i => closed (t i),?_,grow.comp inc⟩
  intro x
  let i := max (x+1) (D (x+1)).card
  have le : x+1 ≤ t i := Nat.le_findGreatest (P := fun j => (D j).card ≤ i)
    (le_max_left _ _) (le_max_right _ _)
  exact ⟨i,grow le (sub (insert x (D x)) (mem_insert_self _ _))⟩

/-- Inclusion of enumerated closed sets preserves the unsigned tables
and the names of all old points. -/
theorem enumerationEmbedding {m n : ℕ} {u : Fin m ↪ ℕ} {v : Fin n ↪ ℕ}
    (closed : s.data.part (univ.map u)) (sub : univ.map u ⊆ univ.map v) :
    ∃ f : UnsignedCode.Embedding (Unsigned.enumerate s.data u) (Unsigned.enumerate s.data v),
      ∀ a, v (f a) = u a := by
  obtain ⟨g,rfl⟩ := Unsigned.Atlas.factor sub
  rw [s.nested]
  have cl : (Unsigned.enumerate s.data v).part (univ.map g) := by
    change s.data.part ((univ.map g).map v)
    rwa [map_map]
  exact ⟨UnsignedCode.Embedding.pullback _ g cl,fun _ => rfl⟩

/-- An exhaustion in the coordinates used by the child step. Index i
corresponds to mathematical level i+1. -/
theorem exhaustion :
    ∃ (d : ℕ → ℕ) (B : ∀ i, Fin (d i) ↪ ℕ),
      d 0 = 0 ∧ (∀ i, d i ≤ i+1) ∧ (∀ i, s.data.part (univ.map (B i))) ∧
      (∀ x, ∃ i a, B i a = x) ∧
      (∀ i, ∃ f : UnsignedCode.Embedding (Unsigned.enumerate s.data (B i))
        (Unsigned.enumerate s.data (B (i+1))), ∀ a, B (i+1) (f a) = B i a) := by
  obtain ⟨C,zero,size,closed,all,grow⟩ := slowCover s
  choose B hB using fun i => Unsigned.System.exists_enum (C i)
  have part (i) : s.data.part (univ.map (B i)) := by rw [hB]; exact closed i
  refine ⟨fun i => (C i).card,B,by simp [zero],fun i => (size i).trans (Nat.le_succ i),
    part,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := all x
    rw [← hB] at hi
    obtain ⟨a,_,ha⟩ := mem_map.mp hi
    exact ⟨i,a,ha⟩
  · intro i
    apply enumerationEmbedding s (part i)
    rw [hB,hB]
    exact grow (Nat.le_succ i)

end VCSimpler.FO.Auxiliary.Survival
