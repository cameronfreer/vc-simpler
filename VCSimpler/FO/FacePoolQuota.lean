module

public import VCSimpler.FO.Supports
public import Mathlib.Data.Fintype.BigOperators

/-! # Factorial quotas for simultaneous face representations

A case is either a common face or a proper spanning subblock with a specified
pattern. Two orders enter separately. The cone lists contributing pools for a
count, including the case itself. The parent specifies where to reserve space.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset
open scoped Classical

/-- Required number of positions missing a block of size `a`. -/
def q (n a : ℕ) := Nat.factorial (n + 1 - a)

@[simp] theorem q_zero (n : ℕ) : q n 0 = Supports.N n := by simp [q, Supports.N]

/-- `parent = none` indexes the top-level pools. For the empty face their
sum is the whole space. No compatibility of the two orders is used here. -/
structure Plan (ι : Type*) where
  size : ι → ℕ
  cone : ι → Finset ι
  self : ∀ a, a ∈ cone a
  larger : ∀ {a b}, b ∈ cone a → b ≠ a → size a < size b
  parent : ι → Option ι
  grows : ∀ {a b}, parent b = some a → size a < size b
  base : ι
  zero : size base = 0
  roots : ∀ b, b ∈ cone base ↔ parent b = none

namespace Plan

variable {ι : Type*} (P : Plan ι)

noncomputable def strict (a : ι) := (P.cone a).erase a

theorem strict_lt {a b : ι} (h : b ∈ P.strict a) : P.size a < P.size b :=
  P.larger (mem_erase.mp h).2 (mem_erase.mp h).1

/-- Size of the full pool, including every reservation made inside it. -/
noncomputable def b [Fintype ι] (n : ℕ) (a : ι) : ℕ :=
  q n (P.size a) - ∑ d ∈ (P.strict a).attach, b n d.val
termination_by univ.sup P.size - P.size a
decreasing_by
  have h := P.strict_lt d.property
  exact Nat.sub_lt_sub_left (h.trans_le (le_sup (f := P.size) (mem_univ d.val))) h

variable [Fintype ι]

noncomputable def children (a : ι) := univ.filter fun b => P.parent b = some a

@[simp] theorem mem_children {a b : ι} : b ∈ P.children a ↔ P.parent b = some a :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- A uniform sufficient lower bound on the level, independent of all patterns. -/
def threshold := univ.sup P.size + 4 * Fintype.card ι

theorem size_le (a : ι) : P.size a ≤ univ.sup P.size := le_sup (mem_univ a)

variable {n : ℕ}

theorem size_le_level (hn : P.threshold ≤ n) (a : ι) : P.size a ≤ n :=
  (P.size_le a).trans ((Nat.le_add_right _ _).trans hn)

/-- Induction in decreasing order of size, shared by the count and allocation proofs. -/
theorem descending {C : ι → Prop}
    (step : ∀ a, (∀ d, P.size a < P.size d → C d) → C a) (a : ι) : C a := by
  refine (measure fun i => univ.sup P.size - P.size i).wf.induction a ?_
  intro i ih
  exact step i fun d h => ih d (Nat.sub_lt_sub_left (h.trans_le (P.size_le d)) h)

/-- The factorial drop dominates any one of the finite lists of larger cases. -/
theorem small_sum (hn : P.threshold ≤ n) (a : ι) (D : Finset ι)
    (hD : ∀ d ∈ D, P.size a < P.size d) (f : ι → ℕ)
    (hf : ∀ d ∈ D, f d ≤ q n (P.size d)) :
    4 * ∑ d ∈ D, f d < q n (P.size a) := by
  have ha := P.size_le_level hn a
  have hsum : ∑ d ∈ D, f d ≤ D.card * Nat.factorial (n - P.size a) := by
    refine sum_le_card_nsmul D f _ fun d hd => (hf d hd).trans (Nat.factorial_le ?_)
    have := hD d hd
    omega
  have hfactor : 4 * D.card < n - P.size a + 1 := by
    have := card_le_univ D
    have := P.size_le a
    unfold threshold at hn
    omega
  refine (Nat.mul_le_mul_left 4 hsum).trans_lt ?_
  rw [← Nat.mul_assoc, q, show n + 1 - P.size a = n - P.size a + 1 by omega,
    Nat.factorial_succ]
  exact Nat.mul_lt_mul_of_pos_right hfactor (Nat.factorial_pos _)

theorem b_eq (n : ℕ) (a : ι) :
    P.b n a = q n (P.size a) - ∑ d ∈ P.strict a, P.b n d := by
  rw [b, ← sum_attach _ (P.b n)]

theorem b_le (n : ℕ) (a : ι) : P.b n a ≤ q n (P.size a) := by
  rw [P.b_eq]
  exact Nat.sub_le _ _

theorem strict_small (hn : P.threshold ≤ n) (a : ι) :
    4 * ∑ d ∈ P.strict a, P.b n d < q n (P.size a) :=
  P.small_sum hn a _ (fun _ h => P.strict_lt h) _ fun d _ => P.b_le n d

theorem b_large (hn : P.threshold ≤ n) (a : ι) : q n (P.size a) < 2 * P.b n a := by
  have := P.strict_small hn a
  rw [P.b_eq]
  omega

theorem b_pos (hn : P.threshold ≤ n) (a : ι) : 0 < P.b n a := by
  have := P.b_large hn a
  omega

theorem sum_cone (hn : P.threshold ≤ n) (a : ι) :
    ∑ d ∈ P.cone a, P.b n d = q n (P.size a) := by
  rw [← add_sum_erase _ _ (P.self a)]
  change P.b n a + ∑ d ∈ P.strict a, P.b n d = _
  have := P.strict_small hn a
  rw [P.b_eq]
  omega

theorem unique (hn : P.threshold ≤ n) {f : ι → ℕ}
    (hf : ∀ a, ∑ d ∈ P.cone a, f d = q n (P.size a)) : f = P.b n := by
  funext a
  refine P.descending (C := fun i => f i = P.b n i) ?_ a
  intro i ih
  have e := (hf i).trans (P.sum_cone hn i).symm
  rw [← add_sum_erase _ _ (P.self i), ← add_sum_erase _ (P.b n) (P.self i)] at e
  exact Nat.add_right_cancel (e.trans (congrArg (P.b n i + ·)
    (sum_congr rfl fun d hd => (ih d (P.strict_lt hd)).symm)))

theorem sum_roots (hn : P.threshold ≤ n) :
    ∑ i ∈ P.cone P.base, P.b n i = Supports.N n := by
  rw [P.sum_cone hn, P.zero, q_zero]

theorem children_small (hn : P.threshold ≤ n) (a : ι) :
    2 * ∑ d ∈ P.children a, P.b n d < P.b n a := by
  have := P.small_sum hn a (P.children a) (fun _ h => P.grows (P.mem_children.mp h))
    (P.b n) (fun d _ => P.b_le n d)
  have := P.b_large hn a
  omega

/-- Positions left over after all immediate children have reserved their pools. -/
noncomputable def free (n : ℕ) (a : ι) :=
  P.b n a - ∑ d ∈ P.children a, P.b n d

theorem free_pos (hn : P.threshold ≤ n) (a : ι) : 0 < P.free n a := by
  have := P.children_small hn a
  unfold free
  omega

theorem free_add_children (hn : P.threshold ≤ n) (a : ι) :
    P.free n a + ∑ d ∈ P.children a, P.b n d = P.b n a := by
  have := P.children_small hn a
  unfold free
  omega

/-- Each nonroot contributes once to its parent, so all private pieces together
have exactly the total size of the root pools. -/
theorem sum_free (hn : P.threshold ≤ n) :
    ∑ i, P.free n i = Supports.N n := by
  have h := sum_fiberwise (univ : Finset ι) P.parent (P.b n)
  have hroot : univ.filter (fun i => P.parent i = none) = P.cone P.base := by
    ext i
    simp [P.roots]
  rw [Fintype.sum_option, hroot, P.sum_roots hn] at h
  apply Nat.add_right_cancel (m := ∑ i, ∑ d ∈ P.children i, P.b n d)
  rw [← sum_add_distrib, sum_congr rfl (fun i _ => P.free_add_children hn i)]
  exact h.symm

end Plan

end VCSimpler.FO.FacePool
