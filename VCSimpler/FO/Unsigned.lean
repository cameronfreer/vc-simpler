module

public import Mathlib.Data.Finset.Lattice.Lemmas

/-! # Unsigned changes and restriction of schedules

Masks are finite subsets of a common ambient type. The part predicate and grade
function are separate so that forgetting parts leaves every grade unchanged.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned

open Finset

variable {X : Type*} [DecidableEq X]
  {P Q : Finset X → Prop} {g : Finset X → ℕ} {A B E F R W : Finset X}

def InterClosed (P : Finset X → Prop) : Prop :=
  ∀ ⦃A E⦄, P A → P E → P (A ∩ E)

def Change (P : Finset X → Prop) (g : Finset X → ℕ) (B W : Finset X) : Prop :=
  W ⊆ B ∧ ∀ ⦃A E⦄, P A → P E → A ⊆ E →
    g (B ∩ A) = g (B ∩ E) → W ∩ A = B ∩ A → W ∩ E = B ∩ E

namespace Change

theorem refl (B : Finset X) : Change P g B B :=
  ⟨Subset.refl _, fun _ _ _ _ _ _ _ => rfl⟩

theorem trans (h : Change P g B W) (j : Change P g W R) : Change P g B R := by
  refine ⟨j.1.trans h.1, fun A E a e sub grades fixed => ?_⟩
  have wa : W ∩ A = B ∩ A := Finset.Subset.antisymm
    (inter_subset_inter_right h.1) (fixed ▸ inter_subset_inter_right j.1)
  have we := h.2 a e sub grades wa
  exact (j.2 a e sub (by rw [wa, we, grades]) (fixed.trans wa.symm)).trans we

theorem restrict (h : Change P g B W) (closed : InterClosed P) (a : P A) :
    Change P g (B ∩ A) (W ∩ A) := by
  refine ⟨inter_subset_inter_right h.1, fun D E d e sub grades fixed => ?_⟩
  simp only [inter_assoc] at grades fixed ⊢
  exact h.2 (closed a d) (closed a e) (inter_subset_inter_left sub) grades fixed

theorem rigid (h : Change P g B W) (a : P A) (f : P F) (af : A ⊆ F)
    (bf : B ⊆ F) (eq : g (B ∩ A) = g B) (fixed : W ∩ A = B ∩ A) : W = B := by
  have b := inter_eq_left.mpr bf
  have w := inter_eq_left.mpr (h.1.trans bf)
  exact w.symm.trans ((h.2 a f af (by rw [b, eq]) fixed).trans b)

theorem empty (zero : ∀ D, g D = 0 ↔ D = ∅) (B : Finset X) :
    Change P g B ∅ := by
  refine ⟨empty_subset _, fun A E _ _ _ grades fixed => ?_⟩
  rw [empty_inter] at fixed ⊢
  exact ((zero _).mp (grades.symm.trans ((zero _).mpr fixed.symm))).symm

theorem forget (h : Change P g B W) (sub : ∀ ⦃D⦄, Q D → P D) : Change Q g B W :=
  ⟨h.1, fun _ _ a e => h.2 (sub a) (sub e)⟩

/-- Inside a retained part it suffices to retain the traces of the old tests. -/
theorem restore (h : Change Q g B W) (ba : B ⊆ A)
    (keep : ∀ ⦃D⦄, P D → Q (A ∩ D)) : Change P g B W := by
  refine ⟨h.1, fun D E d e sub grades fixed => ?_⟩
  have test := h.2 (keep d) (keep e) (inter_subset_inter_left sub)
  simp only [← inter_assoc, inter_eq_left.mpr ba, inter_eq_left.mpr (h.1.trans ba)] at test
  exact test grades fixed

end Change

/-- Clause (ii) at one mask and one part. -/
def Lifts (P : Finset X → Prop) (g : Finset X → ℕ) (B A : Finset X) : Prop :=
  ∀ ⦃R⦄, Change P g (B ∩ A) R → ∃ W, Change P g B W ∧ W ∩ A = R ∧ g W = g R

theorem Lifts.whole (sub : B ⊆ F) : Lifts P g B F := by
  intro R h
  rw [inter_eq_left.mpr sub] at h
  exact ⟨R, h, inter_eq_left.mpr (h.1.trans sub), rfl⟩

theorem Lifts.trans (outer : Lifts P g B E) (inner : Lifts P g (B ∩ E) A)
    (sub : A ⊆ E) : Lifts P g B A := by
  intro R h
  have ea : E ∩ A = A := by rw [inter_comm, inter_eq_left.mpr sub]
  obtain ⟨S, hs, sa, gs⟩ := inner (R := R) (by rw [inter_assoc, ea]; exact h)
  obtain ⟨W, hw, we, gw⟩ := outer hs
  refine ⟨W, hw, ?_, gw.trans gs⟩
  rw [← we, inter_assoc, ea] at sa
  exact sa

theorem Lifts.proper (lift : Lifts P g B A) (drop : g (B ∩ A) < g B) :
    ∃ W, Change P g B W ∧ W ⊂ B ∧ W ∩ A = B ∩ A ∧ g W = g (B ∩ A) := by
  obtain ⟨W, h, fixed, eq⟩ := lift (Change.refl _)
  refine ⟨W, h, ⟨h.1, fun back => ?_⟩, fixed, eq⟩
  exact (ne_of_lt drop) (eq.symm.trans (congrArg g (Finset.Subset.antisymm h.1 back)))

theorem Lifts.forget (lift : Lifts P g B A) (sub : ∀ ⦃D⦄, Q D → P D)
    (keep : ∀ ⦃D⦄, P D → Q (A ∩ D)) : Lifts Q g B A := by
  intro R h
  obtain ⟨W, hw, wa, eq⟩ := lift (h.restore inter_subset_right keep)
  exact ⟨W, hw.forget sub, wa, eq⟩

/-- Schedules are represented by their nested threshold sets. Membership at
every threshold represents infinity. Rows use the same threshold representation. -/
structure Legal (P : Finset X → Prop) (g : Finset X → ℕ)
    (row : Finset X → ℕ → Finset X) (B : Finset X) (r : ℕ → Finset X) : Prop where
  positive : ∀ t, t ≤ 1 → r t = B
  nested : ∀ t, r (t + 1) ⊆ r t
  cap : (∀ t, t ≤ g B → r t = row B t) ∨ (∀ t, t ≤ g B → r t = B)
  start : Change P g B (r (g B))
  step : ∀ t, g B ≤ t → Change P g (r t) (r (t + 1))

namespace Legal

variable {row : Finset X → ℕ → Finset X} {r : ℕ → Finset X}

theorem forget (h : Legal P g row B r) (sub : ∀ ⦃D⦄, Q D → P D) :
    Legal Q g row B r :=
  ⟨h.positive, h.nested, h.cap, h.start.forget sub, fun t ht => (h.step t ht).forget sub⟩

theorem cap_of_low (h : Legal P g row B r) (low : r (g B) ≠ B) :
    ∀ t, t ≤ g B → r t = row B t :=
  h.cap.resolve_right (fun c => low (c _ le_rfl))

/-- Clause (i) supplies the restricted row below the ambient grade.
From that grade onwards each step restricts by intersection closure. -/
theorem restrict (h : Legal P g row B r) (closed : InterClosed P) (a : P A)
    (le : g (B ∩ A) ≤ g B)
    (i : Legal P g row (B ∩ A) (fun t => row B t ∩ A)) :
    Legal P g row (B ∩ A) (fun t => r t ∩ A) := by
  refine ⟨fun t ht => by rw [h.positive t ht],
    fun t => inter_subset_inter_right (h.nested t), ?_, ?_, ?_⟩
  · rcases h.cap with c | c
    · rcases i.cap with d | d
      · exact Or.inl fun t ht => by rw [c t (ht.trans le)]; exact d t ht
      · exact Or.inr fun t ht => by rw [c t (ht.trans le)]; exact d t ht
    · exact Or.inr fun t ht => by rw [c t (ht.trans le)]
  · rcases h.cap with c | c
    · rw [c _ le]
      exact i.start
    · rw [c _ le]
      exact Change.refl _
  · intro t ht
    by_cases high : g B ≤ t
    · exact (h.step t high).restrict closed a
    have next : t + 1 ≤ g B := Nat.lt_of_not_ge high
    rcases h.cap with c | c
    · rw [c t (Nat.le_of_succ_le next), c _ next]
      exact i.step t ht
    · rw [c t (Nat.le_of_succ_le next), c _ next]
      exact Change.refl _

/-- A finite cutoff at or above the grade preserves legality. -/
theorem truncate (h : Legal P g row B r) (zero : ∀ D, g D = 0 ↔ D = ∅)
    {n : ℕ} (bound : g B ≤ n) :
    Legal P g row B (fun t => if t ≤ n then r t else ∅) := by
  constructor
  · intro t ht
    split
    · exact h.positive t ht
    · have z : g B = 0 := by omega
      exact ((zero _).mp z).symm
  · intro t
    by_cases next : t + 1 ≤ n
    · rw [ite_eq_left next, ite_eq_left (Nat.le_of_succ_le next)]
      exact h.nested t
    · rw [ite_eq_right next]
      exact empty_subset _
  · rcases h.cap with c | c
    · exact Or.inl fun t ht => (ite_eq_left (ht.trans bound)).trans (c t ht)
    · exact Or.inr fun t ht => (ite_eq_left (ht.trans bound)).trans (c t ht)
  · rw [ite_eq_left bound]
    exact h.start
  · intro t ht
    by_cases next : t + 1 ≤ n
    · rw [ite_eq_left next, ite_eq_left (Nat.le_of_succ_le next)]
      exact h.step t ht
    · rw [ite_eq_right next]
      exact Change.empty zero _

end Legal

end VCSimpler.FO.Unsigned
