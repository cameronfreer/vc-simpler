module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Canonical supports on arbitrary intersecting parts -/

@[expose] public section

namespace VCSimpler.FO.Tokens

variable {X : Type*} [DecidableEq X]

/-- The number missing on A includes the tokens missing on strictly larger parts.
Those missing on the whole are formal padding. -/
def Counts (P : Finset (Finset X)) (n q : ℕ) (m : Finset X → ℕ) :=
  ∀ A ∈ P, m A + ∑ B ∈ P.filter (A ⊂ ·), m B = q ^ (n - A.card)

variable {P : Finset (Finset X)} {n q : ℕ}

theorem unique {m m' : Finset X → ℕ} (h : Counts P n q m) (h' : Counts P n q m')
    (A : Finset X) (ha : A ∈ P) : m A = m' A := by
  suffices go : ∀ i : ℕ, ∀ B ∈ P, B.card + i > P.sup Finset.card → m B = m' B from
    go (P.sup Finset.card + 1) A ha (by omega)
  intro i
  induction i with
  | zero =>
    intro B hb hi
    have : B.card ≤ P.sup Finset.card := Finset.le_sup hb
    omega
  | succ i ih =>
    intro B hb hi
    have eq : ∑ C ∈ P.filter (B ⊂ ·), m C = ∑ C ∈ P.filter (B ⊂ ·), m' C := by
      refine Finset.sum_congr rfl ?_
      intro C hc
      obtain ⟨hc,sub⟩ := Finset.mem_filter.mp hc
      have := Finset.card_lt_card sub
      exact ih C hc (by omega)
    have e := (h B hb).trans (h' B hb).symm
    rw [eq] at e
    exact Nat.add_right_cancel e

private theorem room (bound : ∀ B ∈ P, B.card ≤ n)
    (A : Finset X) (hq : (P.filter (A ⊂ ·)).card < q) (m : Finset X → ℕ)
    (small : ∀ B ∈ P, A ⊂ B → m B ≤ q ^ (n - B.card)) :
    ∑ B ∈ P.filter (A ⊂ ·), m B < q ^ (n - A.card) := by
  have pos : 0 < q := (Nat.zero_le _).trans_lt hq
  by_cases ha : A.card < n
  · let F := P.filter (A ⊂ ·)
    let k := n - A.card - 1
    have le : ∑ B ∈ F, m B ≤ ∑ _B ∈ F, q ^ k := by
      apply Finset.sum_le_sum
      intro B hb
      obtain ⟨hb,sub⟩ := Finset.mem_filter.mp hb
      have := Finset.card_lt_card sub
      exact (small B hb sub).trans (Nat.pow_le_pow_right pos (by unfold k; omega))
    rw [Finset.sum_const,nsmul_eq_mul] at le
    have card : F.card < q := hq
    refine lt_of_le_of_lt le ?_
    conv_rhs => rw [show n - A.card = k + 1 by unfold k; omega, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right card (Nat.pow_pos pos)
  · have emp : P.filter (A ⊂ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hb
      obtain ⟨hb,sub⟩ := Finset.mem_filter.mp hb
      exact ha ((Finset.card_lt_card sub).trans_le (bound B hb))
    rw [emp,Finset.sum_empty]
    exact Nat.pow_pos pos

theorem positive_counts_of_filter (bound : ∀ B ∈ P, B.card ≤ n)
    (hq : ∀ A ∈ P, (P.filter (A ⊂ ·)).card < q) :
    ∃ m, Counts P n q m ∧ ∀ A ∈ P, 0 < m A := by
  suffices go : ∀ i : ℕ, ∃ m : Finset X → ℕ, ∀ A ∈ P, n - A.card < i →
      m A + ∑ B ∈ P.filter (A ⊂ ·), m B = q ^ (n - A.card) ∧ 0 < m A by
    obtain ⟨m,h⟩ := go (n + 1)
    exact ⟨m,fun A ha => (h A ha (by omega)).1,fun A ha => (h A ha (by omega)).2⟩
  intro i
  induction i with
  | zero => exact ⟨fun _ => 0,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ i ih =>
    obtain ⟨m,hm⟩ := ih
    let f := fun A : Finset X =>
      if n - A.card < i then m A else q ^ (n - A.card) - ∑ B ∈ P.filter (A ⊂ ·), m B
    refine ⟨f,?_⟩
    intro A ha hi
    have lt (B) (hb : B ∈ P) (sub : A ⊂ B) : n - B.card < i := by
      have := Finset.card_lt_card sub
      have := bound B hb
      omega
    have eq : ∑ B ∈ P.filter (A ⊂ ·), f B = ∑ B ∈ P.filter (A ⊂ ·), m B := by
      refine Finset.sum_congr rfl ?_
      intro B hb
      obtain ⟨hb,sub⟩ := Finset.mem_filter.mp hb
      exact ite_eq_left (lt B hb sub)
    rw [eq]
    by_cases old : n - A.card < i
    · rw [show f A = m A from ite_eq_left old]
      exact hm A ha old
    · have h := room bound A (hq A ha) m (fun B hb sub =>
        (Nat.le_add_right ..).trans_eq (hm B hb (lt B hb sub)).1)
      simp only [f,ite_eq_right old]
      exact ⟨Nat.sub_add_cancel h.le,Nat.sub_pos_of_lt h⟩

theorem positive_counts (bound : ∀ B ∈ P, B.card ≤ n) (hq : P.card < q) :
    ∃ m, Counts P n q m ∧ ∀ A ∈ P, 0 < m A :=
  positive_counts_of_filter bound fun _ _ => (Finset.card_filter_le ..).trans_lt hq

/-- Only strict supersets contribute, even if all subsets are closed. -/
theorem power {U : Finset X} (hu : U.card ≤ n) (parts : ∀ B ∈ P, B ⊆ U) :
    ∃ m, Counts P n (2^n) m ∧ ∀ A ∈ P, 0 < m A := by
  apply positive_counts_of_filter fun B hb => (Finset.card_le_card (parts B hb)).trans hu
  intro A ha
  have smaller : P.filter (A ⊂ ·) ⊂ P := Finset.filter_ssubset.mpr ⟨A, ha, fun h => h.2 (by rfl)⟩
  have sub : P ⊆ U.powerset := fun B h => Finset.mem_powerset.mpr (parts B h)
  refine (Finset.card_lt_card smaller).trans_le ((Finset.card_le_card sub).trans ?_)
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) hu

/-- The chosen alphabet works uniformly, even with all subsets as parts. -/
theorem canonical {U : Finset X} (hu : U.card ≤ n) (parts : ∀ B ∈ P, B ⊆ U) :
    ∃ m, Counts P n (2^n+1) m ∧ ∀ A ∈ P, 0 < m A := by
  apply positive_counts fun B hb => (Finset.card_le_card (parts B hb)).trans hu
  have sub : P ⊆ U.powerset := fun B h => Finset.mem_powerset.mpr (parts B h)
  apply Nat.lt_succ_of_le
  refine (Finset.card_le_card sub).trans ?_
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) hu

end VCSimpler.FO.Tokens
