module

public import VCSimpler.FO.FacePoolView

/-! # Simultaneous S3 representations by factorial slots

For every sufficiently large level one choice of slots, edge function and
tags works for every view of the given scheme. In particular we need no
enumeration of the transversals, only of their local cases.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset Supports
open scoped Classical

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] {n : ℕ}

namespace View

variable {X : Type*} [DecidableEq X] {S : Scheme I C}
  {F : Finset X} {parts : Finset (Finset X)} (T : View S F parts)
  (hn : S.plan.threshold ≤ n) {A B : Finset X}

/-- Edges for one view. Only the code of the singleton is inspected. -/
noncomputable def edges (x : X) : Finset (Slot n) :=
  S.edge hn (T.code {x})

@[simp] theorem tag_mem (i : I) (x : X) :
    S.tag hn i ∈ T.edges hn x ↔ i ∈ S.supp (T.code {x}) :=
  S.tag_mem_edge hn i _

/-- Different transversal carriers and enumerations are allowed. -/
theorem coherent {Y : Type*} [DecidableEq Y] {G : Finset Y} {Q : Finset (Finset Y)}
    (U : View S G Q) {x : X} {y : Y} (h : T.code {x} = U.code {y}) :
    T.edges hn x = U.edges hn y := congrArg (S.edge hn) h

theorem not_mem_edge (x : X) (v : Slot n) :
    v ∉ T.edges hn x ↔ v ∈ S.plan.missing hn (T.code {x}) := by
  simp [edges, Scheme.edge]

theorem pin_mem_missing (ha : A ∈ parts) (hb : B ∈ parts) :
    S.plan.pin hn (T.code B) ∈ S.plan.missing hn (T.code A) ↔ A ⊆ B := by
  rw [S.plan.mem_missing hn, T.subset_iff ha hb]
  simp only [Plan.pin_mem_pool]
  rfl

/-- Every subblock occurs as the exact absence at its private position. -/
theorem absent_pin (hb : B ∈ parts) :
    absent (T.edges hn) F (S.plan.pin hn (T.code B)) = B := by
  ext x
  rw [absent, mem_filter, T.not_mem_edge]
  constructor
  · rintro ⟨hx, h⟩
    exact singleton_subset_iff.mp ((T.pin_mem_missing hn (T.single hx) hb).mp h)
  · intro hx
    exact ⟨T.inside hb hx, (T.pin_mem_missing hn (T.single (T.inside hb hx)) hb).mpr
      (singleton_subset_iff.mpr hx)⟩

/-- All positions have a subblock as their exact absence, and for each
subblock the positions missing it are precisely those in the computed pools. -/
theorem slot (v : Slot n) :
    absent (T.edges hn) F v ∈ parts ∧
      ∀ A ∈ parts, A ⊆ absent (T.edges hn) F v ↔ v ∈ S.plan.missing hn (T.code A) := by
  obtain ⟨B, hb, he⟩ := T.effective (S.plan.owner hn v)
  have h (A) (ha : A ∈ parts) : A ⊆ B ↔ v ∈ S.plan.missing hn (T.code A) := by
    rw [he A ha, S.plan.mem_missing hn]
    simp only [Plan.mem_pool]
    rfl
  have eq : absent (T.edges hn) F v = B := by
    ext x
    rw [absent, mem_filter, T.not_mem_edge]
    constructor
    · rintro ⟨hx, hm⟩
      exact singleton_subset_iff.mp ((h {x} (T.single hx)).mpr hm)
    · intro hx
      exact ⟨T.inside hb hx, (h {x} (T.single (T.inside hb hx))).mp (singleton_subset_iff.mpr hx)⟩
  rw [eq]
  exact ⟨hb, h⟩

theorem missing_eq (ha : A ∈ parts) :
    univ \ A.biUnion (T.edges hn) = S.plan.missing hn (T.code A) := by
  ext v
  rw [mem_sdiff, and_iff_right (mem_univ _), ← (T.slot hn v).2 A ha]
  constructor
  · intro h x hx
    exact mem_filter.mpr ⟨T.inside ha hx, fun hv => h (mem_biUnion.mpr ⟨x, hx, hv⟩)⟩
  · intro h hv
    obtain ⟨x, hx, hmem⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp (h hx)).2 hmem

theorem missing_card (ha : A ∈ parts) :
    (univ \ A.biUnion (T.edges hn)).card = q n A.card := by
  rw [T.missing_eq hn ha, S.card_missing hn, T.size ha]

/-- Regroup the simultaneous counts by exact absence to obtain the project's
factorial count equations. -/
theorem counts : Rule.factorial.Counts parts n (mult (T.edges hn) F univ) := by
  intro A ha
  have h : (univ.filter fun v => absent (T.edges hn) F v ∈ insert A (parts.filter (A ⊂ ·))) =
      S.plan.missing hn (T.code A) := by
    ext v
    rw [mem_filter, and_iff_right (mem_univ _), mem_insert, mem_filter,
      and_iff_right (T.slot hn v).1, ← (T.slot hn v).2 A ha, eq_comm, ← le_iff_eq_or_lt]
  rw [← sum_insert (show A ∉ parts.filter (A ⊂ ·) by simp)]
  unfold mult
  rw [sum_card_fiberwise_eq_card_filter, h, S.card_missing hn, T.size ha]
  rfl

/-- The padded S3 block on the common slots. -/
theorem block : Block n (T.edges hn) F parts univ .factorial := by
  refine ⟨?_, T.whole, T.empty, fun _ h => T.single h, fun _ h => T.inside h,
    fun _ ha _ hb => T.inter ha hb, fun _ _ => subset_univ _, fun v _ => (T.slot hn v).1,
    T.counts hn⟩
  exact (T.size T.whole).symm.trans_le (S.plan.size_le_level hn _)

theorem union_card (ha : A ∈ parts) :
    (A.biUnion (T.edges hn)).card = Supports.N n - q n A.card :=
  (T.block hn).card_union ha

theorem edge_card {x : X} (hx : x ∈ F) :
    (T.edges hn x).card = n * Nat.factorial n :=
  (T.block hn).card_support hx

theorem edges_injOn : Set.InjOn (T.edges hn) F :=
  fun _ hx _ hy h => (T.block hn).support_injective hx hy h.le

/-- Deleting only the distinguished position suffices to cut out this subblock. -/
theorem trace_erase_pin (ha : A ∈ parts) :
    trace (T.edges hn) F (univ.erase (S.plan.pin hn (T.code A))) = A := by
  have h : ∀ v : Slot n, trace (T.edges hn) F (univ.erase v) = absent (T.edges hn) F v := by
    intro v
    ext x
    simp [absent, subset_erase]
  rw [h, T.absent_pin hn ha]

theorem part_iff_trace :
    A ∈ parts ↔ ∃ U : Finset (Slot n), trace (T.edges hn) F U = A := by
  constructor
  · exact fun ha => ⟨_, T.trace_erase_pin hn ha⟩
  · rintro ⟨U, rfl⟩
    exact (T.block hn).trace_part _

end View

universe u

/-- One edge function and one tag injection work simultaneously for all
views, even when the family of views is infinite. -/
theorem Scheme.simultaneous (S : Scheme I C) (hn : S.plan.threshold ≤ n) :
    ∃ (edge : Index I C → Finset (Slot n)) (tag : I ↪ Slot n),
      (∀ i a, tag i ∈ edge a ↔ i ∈ S.supp a) ∧
      ∀ {X : Type u} [DecidableEq X] {F : Finset X} {parts : Finset (Finset X)}
        (T : View S F parts), Block n (fun x => edge (T.code {x})) F parts univ .factorial :=
  ⟨S.edge hn, ⟨S.tag hn, S.tag_injective hn⟩, S.tag_mem_edge hn, fun T => T.block hn⟩

end VCSimpler.FO.FacePool
