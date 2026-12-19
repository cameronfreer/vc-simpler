module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Factorial absence counts for intersection-closed parts -/

@[expose] public section

namespace VCSimpler.FO.Factorial

variable {X : Type*} [DecidableEq X]

/-- The number missing on A includes the tokens missing on strictly larger parts.
Those missing on the whole are formal padding. -/
def Counts (P : Finset (Finset X)) (n : ℕ) (m : Finset X → ℕ) :=
  ∀ A ∈ P, m A + ∑ B ∈ P.filter (A ⊂ ·), m B = Nat.factorial (n + 1 - A.card)

variable {F A : Finset X} {P : Finset (Finset X)} {n : ℕ}

theorem unique {m m' : Finset X → ℕ} (h : Counts P n m) (h' : Counts P n m')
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

private theorem least_part (whole : F ∈ P)
    (inter : ∀ A ∈ P, ∀ B ∈ P, A ∩ B ∈ P) {S : Finset X} (hs : S ⊆ F) :
    ∃ C ∈ P, S ⊆ C ∧ ∀ B ∈ P, S ⊆ B → C ⊆ B := by
  suffices aux : ∀ T ⊆ P, ∃ C ∈ P, S ⊆ C ∧ ∀ B ∈ T, S ⊆ B → C ⊆ B from
    aux P (Finset.Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨F, whole, hs, by simp⟩
  | @insert B T _ ih =>
    intro ht
    obtain ⟨hb, ht⟩ := Finset.insert_subset_iff.mp ht
    obtain ⟨C, hc, sc, least⟩ := ih ht
    by_cases sb : S ⊆ B
    · refine ⟨C ∩ B, inter C hc B hb, Finset.subset_inter sc sb, ?_⟩
      intro D hd sd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Finset.inter_subset_right
      · exact Finset.inter_subset_left.trans (least D hd sd)
    · refine ⟨C, hc, sc, ?_⟩
      intro D hd sd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact (sb sd).elim
      · exact least D hd sd

private theorem room_of_inter (bound : F.card ≤ n) (whole : F ∈ P)
    (inside : ∀ B ∈ P, B ⊆ F) (inter : ∀ B ∈ P, ∀ C ∈ P, B ∩ C ∈ P)
    (ha : A ∈ P) (m : Finset X → ℕ)
    (counts : ∀ B ∈ P, A ⊂ B →
      m B + ∑ C ∈ P.filter (B ⊂ ·), m C = Nat.factorial (n + 1 - B.card)) :
    ∑ B ∈ P.filter (A ⊂ ·), m B < Nat.factorial (n + 1 - A.card) := by
  let D := F \ A
  let T := P.filter (A ⊂ ·)
  let k := n - A.card
  -- Each strict superset contributes once for every new point it contains.
  have cover : ∑ B ∈ T, m B ≤ ∑ x ∈ D, ∑ B ∈ T.filter (x ∈ ·), m B := by
    simp only [Finset.sum_filter (s := T)]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro B hb
    obtain ⟨hb, sub⟩ := Finset.mem_filter.mp hb
    obtain ⟨x, hx, hxa⟩ := Finset.exists_of_ssubset sub
    have xd : x ∈ D := Finset.mem_sdiff.mpr ⟨inside B hb hx, hxa⟩
    exact (ite_eq_left hx).symm.trans_le (Finset.single_le_sum
      (f := fun y => if y ∈ B then m B else 0) (fun _ _ => Nat.zero_le _) xd)
  have perPoint (x) (hx : x ∈ D) :
      ∑ B ∈ T.filter (x ∈ ·), m B ≤ Nat.factorial k := by
    obtain ⟨xf, xa⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨C, hc, sc, least⟩ := least_part whole inter
      (Finset.insert_subset_iff.mpr ⟨xf, inside A ha⟩)
    obtain ⟨xc, ac⟩ := Finset.insert_subset_iff.mp sc
    have strict : A ⊂ C := ⟨ac, fun h => xa (h xc)⟩
    have sub : T.filter (x ∈ ·) ⊆ insert C (P.filter (C ⊂ ·)) := by
      intro B hb
      obtain ⟨hb, xb⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb, ab⟩ := Finset.mem_filter.mp hb
      have cb := least B hb (Finset.insert_subset_iff.mpr ⟨xb, ab.1⟩)
      by_cases e : C = B
      · exact Finset.mem_insert.mpr (.inl e.symm)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
          ⟨hb, Finset.ssubset_iff_subset_ne.mpr ⟨cb, e⟩⟩))
    refine (Finset.sum_le_sum_of_subset (f := m) sub).trans ?_
    rw [Finset.sum_insert (by simp), counts C hc strict]
    have := Finset.card_lt_card strict
    exact Nat.factorial_le (by unfold k; omega)
  have ha_le := (Finset.card_le_card (inside A ha)).trans bound
  have hd : D.card ≤ k := by
    unfold D k
    rw [Finset.card_sdiff_of_subset (inside A ha)]
    exact Nat.sub_le_sub_right bound _
  refine cover.trans_lt ((Finset.sum_le_card_nsmul D _ _ perPoint).trans_lt ?_)
  rw [nsmul_eq_mul, show n + 1 - A.card = k + 1 by unfold k; omega, Nat.factorial_succ]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hd) (Nat.factorial_pos k)

/-- Descending subtraction leaves a positive multiplicity for every part. -/
theorem canonical (bound : F.card ≤ n) (whole : F ∈ P)
    (inside : ∀ B ∈ P, B ⊆ F) (inter : ∀ B ∈ P, ∀ C ∈ P, B ∩ C ∈ P) :
    ∃ m, Counts P n m ∧ ∀ A ∈ P, 0 < m A := by
  suffices go : ∀ i : ℕ, ∃ m : Finset X → ℕ, ∀ A ∈ P, n - A.card < i →
      m A + ∑ B ∈ P.filter (A ⊂ ·), m B = Nat.factorial (n + 1 - A.card) ∧ 0 < m A by
    obtain ⟨m,h⟩ := go (n + 1)
    exact ⟨m,fun A ha => (h A ha (by omega)).1,fun A ha => (h A ha (by omega)).2⟩
  intro i
  induction i with
  | zero => exact ⟨fun _ => 0,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ i ih =>
    obtain ⟨m,hm⟩ := ih
    let f := fun A : Finset X =>
      if n - A.card < i then m A else Nat.factorial (n + 1 - A.card) - ∑ B ∈ P.filter (A ⊂ ·), m B
    refine ⟨f,?_⟩
    intro A ha hi
    have lt (B) (hb : B ∈ P) (sub : A ⊂ B) : n - B.card < i := by
      have := Finset.card_lt_card sub
      have := (Finset.card_le_card (inside B hb)).trans bound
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
    · have h := room_of_inter bound whole inside inter ha m
        (fun B hb sub => (hm B hb (lt B hb sub)).1)
      simp only [f,ite_eq_right old]
      exact ⟨Nat.sub_add_cancel h.le,Nat.sub_pos_of_lt h⟩

end VCSimpler.FO.Factorial
