module

public import VCSimpler.FO.FaceShapeLevels

/-! # From traces on the boundary of each face to representations -/

@[expose] public section

namespace VCSimpler.FO.FacePool.Shape

open Finset Unsigned Cardinal
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] [DecidableEq X] (F : FaceFamily G X)

/-- The face-by-face condition. No comparison between the tables at
different sets of generators of the same size is needed. -/
def Traces : Prop :=
  ∀ s, 1 < s.card → ∀ A, (F.block s).part A → A.card < F.size s →
    ∃ t ⊂ s, ∃ B, (F.block t).part B ∧
      A.map (F.pos s) ∩ s.ssubsets.biUnion (pts F) = B.map (F.pos t)

theorem boundary_eq (A : Finset X) :
    boundaryOf F.support A = A ∩ (A.biUnion F.support).ssubsets.biUnion (pts F) := by
  ext x
  rw [boundaryOf,mem_filter,mem_inter,mem_biUnion]
  refine and_congr_right fun hx => ?_
  constructor
  · intro ne
    exact ⟨_,mem_ssubsets.mpr (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_biUnion_of_mem F.support hx,ne⟩), (F.mem _ x).mpr (Subset.refl _)⟩
  · rintro ⟨t,ht,h⟩ eq
    exact (mem_ssubsets.mp ht).2 (eq ▸ (F.mem t x).mp h)

/-- In the smallest face carrying A, the trace of A on the union of
earlier faces is a part of a strictly smaller face. -/
def of_traces (m : ℕ → ℕ) (zero : m 0 = 0) (one : m 1 = 1)
    (mono : StrictMono m) (pad : ∀ s, F.size s = m s.card) (tr : Traces F) :
    Shape F where
  size := m
  zero := zero
  mono := mono
  padded := pad
  parent := by
    intro A part lt
    let s := A.biUnion F.support
    have large : 1 < s.card := by
      by_contra! le
      have a : A.card < 1 := lt.trans_le ((mono.monotone le).trans_eq one)
      have empty : A = ∅ := card_eq_zero.mp (by omega)
      simp [empty,zero] at lt
    have cov : A ⊆ univ.map (F.pos s) :=
      fun x hx => (F.mem s x).mpr (subset_biUnion_of_mem _ hx)
    obtain ⟨U,_,eq⟩ := subset_map_iff.mp cov
    have u : (F.block s).part U := (F.atlas.part_map (F.chart s) U).mpr (by rw [← eq]; exact part)
    have sm : U.card < F.size s := by
      have sz : A.card = U.card := (congrArg Finset.card eq).trans (card_map _)
      exact sz.symm.trans_lt (lt.trans_eq (pad s).symm)
    obtain ⟨t,sub,B,b,h⟩ := tr s large U u sm
    have iden : boundaryOf F.support A = B.map (F.pos t) := by
      rw [boundary_eq]
      exact (congrArg (fun Z => Z ∩ s.ssubsets.biUnion (pts F)) eq).trans h
    rw [iden]
    refine ⟨(F.atlas.part_map (F.chart t) B).mp b,Finset.ssubset_of_subset_of_ssubset ?_ sub⟩
    exact biUnion_subset.mpr fun x hx =>
      (F.mem t x).mp (map_subset_map.mpr (subset_univ B) hx)

omit [DecidableEq G] in
/-- Starting with the finite data of a supported family, compute its
size and deletion height and represent all its faces at successive
levels. No assumption about pattern keys or simultaneous representations
is needed. This assertion concerns the prescribed path before extension
requests are filled. -/
theorem represent_exhausted {α : Ordinal.{0}} (large : ℵ₀ ≤ α.card) (small : α.card ≤ 𝔠)
    {A : FaceFamily (α.ToType × ℕ) X} (gen : (α.ToType × ℕ) ↪ X)
    (m : ℕ → ℕ) (zero : m 0 = 0) (one : m 1 = 1)
    (mono : StrictMono m) (pad : ∀ s, A.size s = m s.card) (tr : Traces A)
    (L : A.Labels α.ToType) (pieces : A.Ambient gen) (stamp : L.Stamped gen)
    (dep : ∀ s x, L.mark s x ≠ none) :
    #X = α.card ∧ A.atlas.system.IsHeight α ∧ A.atlas.system.remaining α = ∅ ∧
    ∃ e : (α.ToType × ℕ) ↪ (ℕ → Fin 2), Nonempty (Levels A e) := by
  have sz := generator_card large
  have : Infinite (α.ToType × ℕ) := aleph0_le_mk_iff.mp (large.trans_eq sz.symm)
  obtain ⟨_,ht,empty⟩ := FaceFamily.exhausted_of_faces L pieces stamp dep
  exact ⟨(A.card_eq gen).trans sz,ht,empty,
    (of_traces A m zero one mono pad tr).represent (sz.trans_le small)⟩

end
end VCSimpler.FO.FacePool.Shape
