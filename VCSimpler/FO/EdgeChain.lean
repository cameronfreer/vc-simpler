module

public import VCSimpler.FO.MarkerBlock
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.FinCases

/-! # Infinite closure of a finite family of abstract edge points -/

@[expose] public section

namespace VCSimpler.FO.EdgeChain

inductive Point
  | a (k : Fin 3)
  | v (i : ℕ)
  deriving DecidableEq

open Point

def anchor (i : ℕ) := a ⟨i % 3, by omega⟩
def F (i : ℕ) : Set Point := {anchor i, v i, v (i+1)}
def Light (x y : Point) := ∃ i, x ∈ F i ∧ y ∈ F i

theorem covered (x : Point) : ∃ i, x ∈ F i := by
  cases x with
  | a k => exact ⟨k.val, by simp [F, anchor, Nat.mod_eq_of_lt k.isLt]⟩
  | v i => exact ⟨i, by simp [F]⟩

theorem overlap {i j : ℕ} (ne : i ≠ j) : (F i ∩ F j).Subsingleton := by
  intro x hx y hy
  cases x <;> cases y <;> simp [F, anchor, Fin.ext_iff] at * <;> omega

theorem unique_pair (i j : ℕ) : v i ∈ F j ∧ anchor i ∈ F j ↔ j = i := by
  simp [F, anchor, Fin.ext_iff]
  omega

/-- Two distinct points of a triple have no common light neighbor outside it. -/
theorem common {i : ℕ} {x y z : Point} (hx : x ∈ F i) (hy : y ∈ F i)
    (ne : x ≠ y) (xz : Light x z) (yz : Light y z) : z ∈ F i := by
  obtain ⟨j, xj, zj⟩ := xz
  obtain ⟨k, yk, zk⟩ := yz
  cases x <;> cases y <;> cases z <;> simp [F, anchor, Fin.ext_iff] at * <;> omega

theorem light_iff (S : Set Point) : S.Pairwise Light ↔ ∃ i, S ⊆ F i := by
  constructor
  · intro h
    have pair {x y} (hx : x ∈ S) (hy : y ∈ S) : Light x y := by
      by_cases e : x = y
      · subst y
        obtain ⟨i, hi⟩ := covered x
        exact ⟨i, hi, hi⟩
      exact h hx hy e
    by_cases small : S.Subsingleton
    · rcases Set.subsingleton_iff_eq_empty_or_singleton.mp small with rfl | ⟨x, rfl⟩
      · exact ⟨0, Set.empty_subset _⟩
      · obtain ⟨i, hi⟩ := covered x
        exact ⟨i, Set.singleton_subset_iff.mpr hi⟩
    obtain ⟨x, hx, y, hy, ne⟩ := Set.not_subsingleton_iff.mp small
    obtain ⟨i, xi, yi⟩ := pair hx hy
    exact ⟨i, fun _ hz => common xi yi ne (pair hx hz) (pair hy hz)⟩
  · rintro ⟨i, sub⟩ _ hx _ hy _
    exact ⟨i, sub hx, sub hy⟩

def Part (i : ℕ) (A : Set Point) := A ⊆ F i ∧ (A.Subsingleton ∨ A = F i)
def Closed (S : Set Point) := ∀ i, Part i (S ∩ F i)

theorem part_iff (i : ℕ) (A : Set Point) :
    Part i A ↔ A = ∅ ∨ (∃ x ∈ F i, A = {x}) ∨ A = F i := by
  simp only [Part, Set.subsingleton_iff_eq_empty_or_singleton]
  constructor
  · rintro ⟨sub, (rfl | ⟨x, rfl⟩) | rfl⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨x, sub rfl, rfl⟩)
    · exact .inr (.inr rfl)
  · rintro (rfl | ⟨x, hx, rfl⟩ | rfl) <;> simp_all

theorem triple_closed (i : ℕ) : Closed (F i) := by
  intro j
  refine ⟨Set.inter_subset_right, ?_⟩
  by_cases e : i = j
  · exact .inr (by simp [e])
  exact .inl (overlap e)

variable {S : Set Point}

theorem Closed.step (h : Closed S) {i : ℕ} (ha : anchor i ∈ S) (hv : v i ∈ S) :
    v (i+1) ∈ S := by
  rcases (h i).2 with small | eq
  · have e := small (show anchor i ∈ S ∩ F i from ⟨ha, by simp [F]⟩)
      (show v i ∈ S ∩ F i from ⟨hv, by simp [F]⟩)
    simp [anchor] at e
  exact (show v (i+1) ∈ S ∩ F i by rw [eq]; simp [F]).1

theorem least_triple (i : ℕ) :
    IsLeast {T : Set Point | Closed T ∧ anchor i ∈ T ∧ v i ∈ T} (F i) := by
  refine ⟨⟨triple_closed i, by simp [F], by simp [F]⟩, ?_⟩
  rintro T ⟨h, ha, hv⟩
  show F i ⊆ T
  intro x hx
  simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> first | exact ha | exact hv | exact h.step ha hv

theorem Closed.all (h : Closed S) (ha : ∀ k, a k ∈ S) (h₀ : v 0 ∈ S) (i : ℕ) :
    v i ∈ S := by
  induction i with
  | zero => exact h₀
  | succ i ih => exact h.step (ha _) ih

theorem Closed.infinite (h : Closed S) (ha : ∀ k, a k ∈ S) (h₀ : v 0 ∈ S) :
    S.Infinite :=
  (Set.infinite_range_of_injective (f := v) (fun _ _ => Point.v.inj)).mono
    (Set.range_subset_iff.mpr (h.all ha h₀))

theorem no_finite_closure :
    ∃ seed : Finset Point, seed.card = 4 ∧ ∀ T : Set Point, ↑seed ⊆ T → Closed T → T.Infinite := by
  refine ⟨{a 0, a 1, a 2, v 0}, by decide, fun T sub h => h.infinite ?_ (sub (by simp))⟩
  intro k
  apply sub
  fin_cases k <;> simp

/-! ## Two possible signed rows on each triple -/

open Finset Signed
attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

def label (i : ℕ) (k : Fin 3) : Point :=
  if k = 0 then anchor i else if k = 1 then v i else v (i+1)

theorem label_injective (i : ℕ) : Function.Injective (label i) := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [label, anchor]

theorem label_image (i : ℕ) : label i '' (↑(univ : Finset (Fin 3)) : Set _) = F i := by
  ext x
  simp [Fin.exists_fin_succ, label, F, eq_comm]

/-- All proper rows have magnitude equal to their size. -/
def block (b : Fin 2) : Signed.Block (Fin 3) where
  __ := MarkerBlock.block 1
  mag B x := if x ∈ B then if B = univ then b.val + 1 else B.card else 0
  positive := by
    intro B x hx
    rw [ite_eq_left hx]
    split
    · omega
    · exact card_pos.mpr ⟨x, hx⟩
  bounded := by
    intro B x hx
    rw [ite_eq_left hx]
    split
    · subst B
      rw [card_univ, Fintype.card_fin]
      omega
    · exact le_rfl
  outside hx := ite_eq_right hx

variable (b : Fin 2)

theorem whole_row (x : Fin 3) : (block b).mag univ x = b.val + 1 := by simp [block]

theorem inclusion {B W} : (block b).Change B W ↔ W ⊆ B :=
  MarkerBlock.change_iff (n := 1)

theorem parts (i : ℕ) (A : Finset (Fin 3)) :
    (block b).part A ↔ Part i (label i '' (A : Set (Fin 3))) := by
  change A = univ ∨ A.card ≤ 1 ↔ _
  rw [Part, ← label_image, and_iff_right (Set.image_mono (Finset.coe_subset.mpr (subset_univ A))),
    (label_injective i).subsingleton_image_iff, (label_injective i).image_injective.eq_iff,
    Finset.coe_injective.eq_iff, card_le_one_iff_subsingleton, or_comm]

/-- At every depth a request smaller than a proper part is empty. -/
theorem admission_size {E D} (e : (block b).part E) (lt : E ⊂ D)
    {X : Type} [Fintype X] (size : Fintype.card X < E.card) : IsEmpty X :=
  MarkerBlock.admission_size (n := 1) e lt size

theorem legal : (block b).Legal where
  lift := (MarkerBlock.legal 1).lift
  keep := by
    intro V B _ hb
    rw [inter_eq_left.mpr (show B ⊆ V from hb)]
    exact ⟨rfl, fun _ _ => rfl, rfl⟩
  row := by
    intro V B hv
    refine ⟨?_, (inclusion b).mpr (filter_subset _ _), fun k _ => (inclusion b).mpr ?_⟩
    · by_cases h : V = univ
      · rw [h, inter_univ]
        exact Or.inl fun _ hx =>
          min_eq_left (ENat.natCast_le_natCast.mpr ((block b).tables.row_le_grade hx))
      · refine Or.inr fun x hx => min_eq_right (ENat.natCast_le_natCast.mpr ?_)
        have small : V.card ≤ 1 := MarkerBlock.proper_part (n := 1) hv h
        exact (Finset.sup_le fun _ hy => (block b).bounded hy).trans
          ((card_le_card inter_subset_right).trans
            (small.trans ((block b).positive (mem_inter.mp hx).1)))
    · intro x hx
      obtain ⟨hx, le⟩ := Tables.mem_threshold.mp hx
      exact Tables.mem_threshold.mpr ⟨hx, (ENat.natCast_le_natCast.mpr (Nat.le_succ k)).trans le⟩

end VCSimpler.FO.EdgeChain
