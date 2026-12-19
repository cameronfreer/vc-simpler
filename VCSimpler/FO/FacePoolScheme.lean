module

public import VCSimpler.FO.FacePoolSlots
public import Mathlib.Data.Fintype.Powerset

/-! # Simultaneous face and proper-subblock pools

`I` indexes the occupied prefixes. An element of `C` records a pattern on
its support together with a proper spanning subblock in that pattern.
Common faces use a single index each, independent of the pattern.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset
open scoped Classical

abbrev Index (I C : Type*) := Finset I ⊕ C

/-- Data needed for the allocation at a fixed prefix length.
`upper c` lists the proper spanning superblocks in the same pattern,
including `c`. The parent already records the restricted pattern. -/
structure Scheme (I C : Type*) where
  faceSize : Finset I → ℕ
  zero : faceSize ∅ = 0
  mono : ∀ {s t}, s ⊂ t → faceSize s < faceSize t
  support : C → Finset I
  partSize : C → ℕ
  proper : ∀ c, partSize c < faceSize (support c)
  upper : C → Finset C
  self : ∀ c, c ∈ upper c
  same : ∀ {c d}, d ∈ upper c → support d = support c
  larger : ∀ {c d}, d ∈ upper c → d ≠ c → partSize c < partSize d
  parent : C → Index I C
  earlier : ∀ c, Sum.elim id support (parent c) ⊂ support c
  smaller : ∀ c, Sum.elim faceSize partSize (parent c) < partSize c

namespace Scheme

variable {I C : Type*} (S : Scheme I C)

def supp : Index I C → Finset I := Sum.elim id S.support

def size : Index I C → ℕ := Sum.elim S.faceSize S.partSize

theorem faceSize_le {s t : Finset I} (h : s ⊆ t) : S.faceSize s ≤ S.faceSize t := by
  rcases eq_or_ne s t with rfl | hne
  · exact le_rfl
  · exact (S.mono (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)).le

variable [Fintype I] [DecidableEq I]

/-- A common face is contained in precisely the faces above it. -/
def faces (C : Type*) (s : Finset I) : Finset (Index I C) :=
  (univ.filter (s ⊆ ·)).map .inl

noncomputable def cone : Index I C → Finset (Index I C)
  | .inl s => faces C s
  | .inr c => faces C (S.support c) ∪ (S.upper c).map .inr

@[simp] theorem face_mem {s : Finset I} {a : Index I C} :
    Sum.inl s ∈ S.cone a ↔ S.supp a ⊆ s := by
  cases a <;> simp [cone, faces, supp]

@[simp] theorem part_not_mem {c : C} {s : Finset I} :
    Sum.inr c ∉ S.cone (.inl s) := by
  simp [cone, faces]

@[simp] theorem part_mem {c d : C} :
    Sum.inr d ∈ S.cone (.inr c) ↔ d ∈ S.upper c := by
  simp [cone, faces]

/-- In a proper-subblock count the face contribution is the *whole*
cone of its supporting face. This incorporates the second factorial term. -/
noncomputable def plan : Plan (Index I C) where
  size := S.size
  cone := S.cone
  self a := by
    cases a with
    | inl s => exact S.face_mem.mpr (Subset.refl _)
    | inr c => exact S.part_mem.mpr (S.self c)
  larger := by
    rintro (s | c) (t | d) h hne
    · exact S.mono (Finset.ssubset_iff_subset_ne.mpr
        ⟨S.face_mem.mp h, fun e => hne (congrArg Sum.inl e.symm)⟩)
    · exact False.elim (S.part_not_mem h)
    · exact (S.proper c).trans_le (S.faceSize_le (S.face_mem.mp h))
    · exact S.larger (S.part_mem.mp h) fun e => hne (congrArg Sum.inr e)
  parent := Sum.elim (fun _ => none) (fun c => some (S.parent c))
  grows := by
    rintro a (s | c) h
    · cases h
    · cases Option.some.inj h
      exact S.smaller c
  base := .inl ∅
  zero := S.zero
  roots b := by
    cases b <;> simp [supp]

@[simp] theorem parent_face (s : Finset I) : S.plan.parent (.inl s) = none := rfl
@[simp] theorem parent_part (c : C) : S.plan.parent (.inr c) = some (S.parent c) := rfl

theorem earlier_support {a b : Index I C} (h : S.plan.parent b = some a) :
    S.supp a ⊂ S.supp b := by
  cases b with
  | inl s => cases h
  | inr c =>
    cases Option.some.inj h
    exact S.earlier c

theorem support_subset {a b : Index I C} (h : S.plan.Under a b) :
    S.supp a ⊆ S.supp b := by
  induction h with
  | refl => exact Subset.refl _
  | step hp _ ih => exact Subset.trans ih (S.earlier_support hp).1

/-- Contributing pools are incomparable in the reservation forest.
A proper contributor has the original support and a face contributor
is a root with support at least as large. -/
theorem cone_antichain {a x y : Index I C} (hx : x ∈ S.cone a) (hy : y ∈ S.cone a)
    (h : S.plan.Under x y) : x = y := by
  cases y with
  | inl t => exact h.eq_of_root rfl
  | inr d =>
    cases a with
    | inl s => exact False.elim (S.part_not_mem hy)
    | inr c =>
      by_contra hne
      have hlt := h.strict (m := fun i => (S.supp i).card) hne
        (fun hp => card_lt_card (S.earlier_support hp))
      have hsub : S.support d ⊆ S.supp x := by
        rw [S.same (S.part_mem.mp hy)]
        cases x with
        | inl t => exact S.face_mem.mp hx
        | inr e => exact (S.same (S.part_mem.mp hx)).symm.subset
      exact hlt.not_ge (card_le_card hsub)

variable [Fintype C]

/-- Explicit level bound using only the top face size and number of cases. -/
theorem threshold_eq :
    S.plan.threshold = S.faceSize univ + 4 * (2 ^ Fintype.card I + Fintype.card C) := by
  have h : univ.sup S.plan.size = S.faceSize univ := by
    apply Nat.le_antisymm
    · rw [Finset.sup_le_iff]
      rintro (s | c) _
      · exact S.faceSize_le (subset_univ _)
      · exact (S.proper c).le.trans (S.faceSize_le (subset_univ _))
    · exact S.plan.size_le (.inl univ)
  rw [Plan.threshold, h, Fintype.card_sum, Fintype.card_finset]

variable {n : ℕ} (hn : S.plan.threshold ≤ n)

theorem cone_disjoint (a : Index I C) :
    (S.cone a : Set (Index I C)).PairwiseDisjoint (S.plan.pool hn) := by
  intro x hx y hy hne
  exact S.plan.disjoint_of_incomparable hn (fun h => hne (S.cone_antichain hx hy h))
    (fun h => hne (S.cone_antichain hy hx h).symm)

/-- Every case has the required count on the same slots. -/
theorem card_missing (a : Index I C) :
    (S.plan.missing hn a).card = q n (S.size a) :=
  S.plan.card_missing hn a (S.cone_disjoint hn a)

/-- Incidence depends only on the singleton case supplied as input. -/
noncomputable def edge (a : Index I C) : Finset (Slot n) :=
  univ \ S.plan.missing hn a

/-- The same position marks prefix `i` across all transversals. -/
noncomputable def tag (i : I) : Slot n :=
  S.plan.pin hn (.inl (univ.erase i))

theorem tag_injective : Function.Injective (S.tag hn) := by
  intro i j h
  exact (univ.erase_inj (mem_univ i)).mp (Sum.inl.inj (S.plan.pin_injective hn h))

@[simp] theorem tag_mem_edge (i : I) (a : Index I C) :
    S.tag hn i ∈ S.edge hn a ↔ i ∈ S.supp a := by
  rw [tag, edge, mem_sdiff, and_iff_right (mem_univ _),
    S.plan.root_pin_mem_missing hn (S.parent_face _)]
  change (Sum.inl (univ.erase i) ∉ S.cone a) ↔ _
  simp [subset_erase]

theorem edge_card (a : Index I C) :
    (S.edge hn a).card = Supports.N n - q n (S.size a) := by
  rw [edge, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    S.card_missing hn]

theorem edge_width {a : Index I C} (ha : S.size a = 1) :
    (S.edge hn a).card = n * Nat.factorial n := by
  rw [S.edge_card hn, ha]
  simp [Supports.N, q, Nat.factorial_succ, Nat.succ_mul]

include hn

theorem face_total (s : Finset I) :
    ∑ t ∈ univ.filter (s ⊆ ·), S.plan.b n (.inl t) = q n (S.faceSize s) := by
  have h := S.plan.sum_cone hn (.inl s)
  change ∑ x ∈ faces C s, S.plan.b n x = _ at h
  rw [faces, sum_map] at h
  exact h

theorem face_quota (s : Finset I) :
    S.plan.b n (.inl s) + ∑ t ∈ univ.filter (s ⊂ ·), S.plan.b n (.inl t) =
      q n (S.faceSize s) := by
  rw [← S.face_total hn s, ← add_sum_erase _ _ (show s ∈ univ.filter (s ⊆ ·) by simp)]
  have he : (univ.filter (s ⊆ ·)).erase s = univ.filter (s ⊂ ·) := by
    ext t
    simp [Finset.ssubset_iff_subset_ne, and_comm, eq_comm]
  rw [he]

theorem face_b (s : Finset I) :
    S.plan.b n (.inl s) = q n (S.faceSize s) -
      ∑ t ∈ univ.filter (s ⊂ ·), S.plan.b n (.inl t) :=
  (Nat.sub_eq_of_eq_add (S.face_quota hn s).symm).symm

theorem part_total (c : C) :
    q n (S.faceSize (S.support c)) + ∑ d ∈ S.upper c, S.plan.b n (.inr d) =
      q n (S.partSize c) := by
  have hd : Disjoint (faces C (S.support c)) ((S.upper c).map .inr) := by
    apply disjoint_left.mpr
    rintro x hx hy
    obtain ⟨s, _, rfl⟩ := mem_map.mp hx
    simp at hy
  have h := S.plan.sum_cone hn (.inr c)
  change ∑ x ∈ faces C (S.support c) ∪ (S.upper c).map .inr, S.plan.b n x = _ at h
  rw [sum_union hd, faces, sum_map, sum_map] at h
  rw [← S.face_total hn (S.support c)]
  exact h

theorem part_quota (c : C) :
    S.plan.b n (.inr c) + q n (S.faceSize (S.support c)) +
      ∑ d ∈ (S.upper c).erase c, S.plan.b n (.inr d) = q n (S.partSize c) := by
  rw [← S.part_total hn c, ← add_sum_erase _ _ (S.self c)]
  omega

theorem part_b (c : C) :
    S.plan.b n (.inr c) = q n (S.partSize c) - q n (S.faceSize (S.support c)) -
      ∑ d ∈ (S.upper c).erase c, S.plan.b n (.inr d) := by
  have := S.part_quota hn c
  omega

end Scheme

end VCSimpler.FO.FacePool
