module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Monotone.Basic

/-! # Support closure and stabilization along the selected path -/

public section

namespace VCSimpler.FO

variable {X Y : Type*}

/-- Every part is the exact absence set of at least one token (or a pad).
This turns intersection closure into closure under support containment. -/
theorem supported_iff (has : X → Y → Prop) (part : Set X → Prop)
    (absent : ∀ A, part A ↔ ∃ u, ∀ x, x ∈ A ↔ ¬ has x u)
    (S : Set X) (x : X) :
    (∀ u, has x u → ∃ y ∈ S, has y u) ↔ ∀ A, part A → S ⊆ A → x ∈ A := by
  classical
  constructor
  · intro h A ha sub
    obtain ⟨u,hu⟩ := (absent A).mp ha
    apply (hu x).mpr
    intro hx
    obtain ⟨y,hy,hit⟩ := h u hx
    exact (hu y).mp (sub hy) hit
  · intro h u hx
    by_contra fail
    have sub : S ⊆ {z | ¬ has z u} := fun y hy hit => fail ⟨y,hy,hit⟩
    exact h _ ((absent _).mpr ⟨u,fun _ => Iff.rfl⟩) sub hx

/-- Truncating the similarities to a center gives a consistent triangle
when a new reference node is inserted. -/
theorem clone {I : Type*} [LinearOrder I] {a b c : I} (d : I)
    (ha : min b c ≤ a) (hb : min a c ≤ b) (hc : min a b ≤ c) :
    min (min d b) c ≤ min d a ∧ min (min d a) c ≤ min d b ∧
      min (min d a) (min d b) ≤ c := by
  refine ⟨le_min ((min_le_left ..).trans (min_le_left ..)) ?_,
    le_min ((min_le_left ..).trans (min_le_left ..)) ?_,?_⟩
  · exact le_trans (min_le_min (min_le_right ..) le_rfl) ha
  · exact le_trans (min_le_min (min_le_right ..) le_rfl) hb
  · exact le_trans (min_le_min (min_le_right ..) (min_le_right ..)) hc

/-- The images at consecutive levels have the size of the domain part
once weight is low. Eventually the domain is the entire selected set. -/
theorem stabilize {I : Type*} [LinearOrder I] (t w : ℕ → I)
    (cofinal : ∀ a, ∃ n, a ≤ t n) (down : Antitone w)
    (gap : ∀ n, w n = t 0 ∨ t n < w n) (mono : Monotone t)
    {P : ℕ → Type*} (s dom : (n : ℕ) → Finset (P n))
    (part : ∀ n, dom n ⊆ s n)
    (image : ∀ n, w n = t 0 → (s (n+1)).card = (dom n).card) :
    ∃ k, ∀ n ≥ k, w n = t 0 ∧ dom n = s n ∧ (s (n+1)).card = (s n).card := by
  classical
  obtain ⟨i,hi⟩ := cofinal (w 0)
  have low (n) (hn : i ≤ n) : w n = t 0 :=
    (gap n).resolve_right (not_lt_of_ge
      ((down (Nat.zero_le n)).trans (hi.trans (mono hn))))
  let Q := fun m : ℕ => ∃ j ≥ i, (s j).card = m
  have ex : ∃ m, Q m := ⟨_,i,le_rfl,rfl⟩
  obtain ⟨k,hk,he⟩ := Nat.find_spec ex
  refine ⟨k,?_⟩
  intro n hn
  have least : Nat.find ex ≤ (s (n+1)).card :=
    Nat.find_min' ex ⟨n+1,by omega,rfl⟩
  have bound : (s n).card ≤ Nat.find ex := by
    clear least
    induction n, hn using Nat.le_induction with
    | base => exact he.le
    | succ j hj ih =>
      rw [image j (low j (hk.trans hj))]
      exact (Finset.card_le_card (part j)).trans ih
  have hw := low n (hk.trans hn)
  rw [image n hw] at least
  have eq := Finset.eq_of_subset_of_card_le (part n) (bound.trans least)
  exact ⟨hw,eq,(image n hw).trans (congrArg Finset.card eq)⟩

end VCSimpler.FO
