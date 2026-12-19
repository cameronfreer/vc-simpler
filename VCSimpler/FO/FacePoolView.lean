module

public import VCSimpler.FO.FacePoolScheme

/-! # Reading a transversal in the common pool system

A view relates its actual finite subblocks to the common indices. Its data
concern only inclusions, point supports and patterns. The slot construction
then computes all absences, including the effect of promotions that are
inactive in this view.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset
open scoped Classical

theorem Plan.Under.eq_or_parent {ι : Type*} {P : Plan ι} {a x : ι}
    (h : P.Under a x) : a = x ∨ ∃ y, P.parent x = some y ∧ P.Under a y := by
  cases h with
  | refl => exact Or.inl rfl
  | step hp hy => exact Or.inr ⟨_, hp, hy⟩

/-- The non-numerical input for a single transversal. Every face is present.
The selected pattern at a support includes all its proper spanning
superblocks. The boundary condition says exactly that the parent is a
subblock and the new points have the full support. -/
structure View {I C X : Type*} [DecidableEq X] (S : Scheme I C)
    (F : Finset X) (parts : Finset (Finset X)) where
  code : Finset X → Index I C
  inside : ∀ {A}, A ∈ parts → A ⊆ F
  single : ∀ {x}, x ∈ F → {x} ∈ parts
  inter : ∀ {A B}, A ∈ parts → B ∈ parts → A ∩ B ∈ parts
  size : ∀ {A}, A ∈ parts → S.size (code A) = A.card
  faces : ∀ s, ∃ B ∈ parts, code B = .inl s
  face_iff : ∀ {A B s}, A ∈ parts → B ∈ parts → code B = .inl s →
    (A ⊆ B ↔ S.supp (code A) ⊆ s)
  upper_iff : ∀ {A B c d}, A ∈ parts → B ∈ parts → code A = .inr c → code B = .inr d →
    S.support c = S.support d → (A ⊆ B ↔ d ∈ S.upper c)
  complete : ∀ {A c d}, A ∈ parts → code A = .inr c → d ∈ S.upper c →
    ∃ B ∈ parts, code B = .inr d
  boundary : ∀ {B c}, B ∈ parts → code B = .inr c →
    ∃ D ∈ parts, code D = S.parent c ∧ D ⊆ B ∧
      ∀ x ∈ B, x ∉ D → S.supp (code {x}) = S.support c

namespace View

variable {I C X : Type*} [DecidableEq X] {S : Scheme I C}
  {F : Finset X} {parts : Finset (Finset X)} (T : View S F parts)
  {A B : Finset X}

include T in
theorem empty : ∅ ∈ parts := by
  obtain ⟨B, hb, e⟩ := T.faces ∅
  have h := T.size hb
  rw [e] at h
  have he : B = ∅ := card_eq_zero.mp (h.symm.trans S.zero)
  rwa [← he]

theorem supp_mono (ha : A ∈ parts) (hb : B ∈ parts) (h : A ⊆ B) :
    S.supp (T.code A) ⊆ S.supp (T.code B) := by
  obtain ⟨D, hd, e⟩ := T.faces (S.supp (T.code B))
  exact (T.face_iff ha hd e).mp (Subset.trans h ((T.face_iff hb hd e).mpr (Subset.refl _)))

/-- A promotion to a proper spanning subblock changes no smaller support. -/
theorem parent {c : C} (hb : B ∈ parts) (e : T.code B = .inr c) :
    ∃ D ∈ parts, T.code D = S.parent c ∧ D ⊆ B ∧
      ∀ A ∈ parts, A ⊆ B → S.supp (T.code A) ≠ S.support c → A ⊆ D := by
  obtain ⟨D, hd, ed, sub, hnew⟩ := T.boundary hb e
  refine ⟨D, hd, ed, sub, ?_⟩
  intro A ha hab hne x hx
  by_contra hn
  apply hne
  have h := T.supp_mono ha hb hab
  rw [e] at h
  have h' := T.supp_mono (T.single (T.inside ha hx)) ha (singleton_subset_iff.mpr hx)
  rw [hnew x (hab hx) hn] at h'
  exact Subset.antisymm h h'

variable [Fintype I]

include T in
theorem whole : F ∈ parts := by
  obtain ⟨B, hb, e⟩ := T.faces univ
  have h : F ⊆ B := by
    intro x hx
    exact singleton_subset_iff.mp ((T.face_iff (T.single hx) hb e).mpr (subset_univ _))
  rwa [Subset.antisymm h (T.inside hb)]

variable [DecidableEq I]

/-- All contributors to a selected count are selected in this transversal. -/
theorem realizes_cone (ha : A ∈ parts) {y : Index I C} (hy : y ∈ S.cone (T.code A)) :
    ∃ B ∈ parts, T.code B = y := by
  cases y with
  | inl s => exact T.faces s
  | inr d =>
    cases e : T.code A with
    | inl s => rw [e] at hy; exact False.elim (S.part_not_mem hy)
    | inr c => rw [e] at hy; exact T.complete ha e (S.part_mem.mp hy)

theorem part_contributes {d : C} (ha : A ∈ parts) (hb : B ∈ parts)
    (eb : T.code B = .inr d) :
    Sum.inr d ∈ S.cone (T.code A) ↔ S.supp (T.code A) = S.support d ∧ A ⊆ B := by
  cases ea : T.code A with
  | inl s =>
    refine iff_of_false S.part_not_mem ?_
    rintro ⟨hs, hsub⟩
    have h := (T.size ha).trans_le ((card_le_card hsub).trans_eq (T.size hb).symm)
    rw [ea, eb] at h
    change s = S.support d at hs
    rw [hs] at h
    exact (S.proper d).not_ge h
  | inr c =>
    rw [S.part_mem]
    exact ⟨fun h => ⟨(S.same h).symm, (T.upper_iff ha hb ea eb (S.same h).symm).mpr h⟩,
      fun ⟨hs, h⟩ => (T.upper_iff ha hb ea eb hs).mp h⟩

/-- The ancestor test when the last promotion is selected in this view. -/
theorem subset_iff (ha : A ∈ parts) (hb : B ∈ parts) :
    A ⊆ B ↔ ∃ y ∈ S.cone (T.code A), S.plan.Under y (T.code B) := by
  induction B using (measure fun D => S.plan.size (T.code D)).wf.induction with
  | h B ih =>
    cases eb : T.code B with
    | inl s =>
      refine ⟨fun h => ⟨_, S.face_mem.mpr ((T.face_iff ha hb eb).mp h), .refl⟩, ?_⟩
      rintro ⟨y, hy, h⟩
      rw [h.eq_of_root (S.parent_face s)] at hy
      exact (T.face_iff ha hb eb).mpr (S.face_mem.mp hy)
    | inr c =>
      obtain ⟨D, hd, ed, sub, stable⟩ := T.parent hb eb
      have hp : S.plan.parent (T.code B) = some (T.code D) := by rw [eb, ed]; rfl
      have recD := ih D (S.plan.grows hp) hd
      constructor
      · intro h
        by_cases hs : S.supp (T.code A) = S.support c
        · exact ⟨_, (T.part_contributes ha hb eb).mpr ⟨hs, h⟩, .refl⟩
        obtain ⟨y, hy, hD⟩ := recD.mp (stable A ha h hs)
        exact ⟨y, hy, .step (by rw [← eb]; exact hp) hD⟩
      · rintro ⟨y, hy, h⟩
        rcases h.eq_or_parent with rfl | ⟨z, hz, hz'⟩
        · exact ((T.part_contributes ha hb eb).mp hy).2
        rw [← eb, hp] at hz
        cases Option.some.inj hz
        exact Subset.trans (recD.mpr ⟨y, hy, hz'⟩) sub

/-- If the owner has an inactive pattern, walk up the parent chain until
the first selected case. No contributing cone contains a skipped case. -/
theorem effective (x : Index I C) :
    ∃ B ∈ parts, ∀ A ∈ parts,
      A ⊆ B ↔ ∃ y ∈ S.cone (T.code A), S.plan.Under y x := by
  induction x using (measure S.plan.size).wf.induction with
  | h x ih =>
    by_cases h : ∃ B ∈ parts, T.code B = x
    · obtain ⟨B, hb, rfl⟩ := h
      exact ⟨B, hb, fun _ ha => T.subset_iff ha hb⟩
    cases x with
    | inl s => exact False.elim (h (T.faces s))
    | inr c =>
      obtain ⟨B, hb, hB⟩ := ih (S.parent c) (S.plan.grows (S.parent_part c))
      refine ⟨B, hb, fun A ha => ?_⟩
      rw [hB A ha]
      constructor
      · rintro ⟨y, hy, h⟩
        exact ⟨y, hy, .step (S.parent_part c) h⟩
      · rintro ⟨y, hy, hu⟩
        rcases hu.eq_or_parent with rfl | ⟨z, hz, hz'⟩
        · exact False.elim (h (T.realizes_cone ha hy))
        cases Option.some.inj ((S.parent_part c).symm.trans hz)
        exact ⟨y, hy, hz'⟩

end View

end VCSimpler.FO.FacePool
