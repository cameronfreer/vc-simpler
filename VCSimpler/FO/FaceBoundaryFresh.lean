module

public import VCSimpler.FO.FaceBoundarySize

/-! # Placing the new points of a completed face on its own support -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds Completion
open FaceCompletion
open scoped Classical
noncomputable section

variable {G J : Type} {s : Finset G} {n m : ℕ}

/-- Keep the old positions and use the new indices as serial numbers on support `s`. -/
theorem extend_coordinates_fresh (e : Fin n ↪ Fin m) (f : Fin n ↪ Finset G × ℕ)
    (old : ∀ i, (f i).1 ⊂ s) :
    ∃ g : Fin m ↪ Finset G × ℕ, e.trans g = f ∧
      ∀ y ∉ univ.map e, g y = (s, y.val) := by
  let pos := Function.extend e f (fun y => (s, y.val))
  have kept (i) : pos (e i) = f i := e.injective.extend_apply _ _ i
  have fresh (y) (hy : y ∉ univ.map e) : pos y = (s, y.val) :=
    Function.extend_apply' _ _ y (fun ⟨i, eq⟩ => hy (mem_map.mpr ⟨i, mem_univ _, eq⟩))
  have sep (i) (y) (hy : y ∉ univ.map e) : pos (e i) ≠ pos y := by
    rw [kept, fresh y hy]
    exact fun h => (Finset.ssubset_iff_subset_ne.mp (old i)).2 (congrArg Prod.fst h)
  have inj : Function.Injective pos := by
    intro x y h
    by_cases hx : x ∈ univ.map e
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      by_cases hy : y ∈ univ.map e
      · obtain ⟨j, _, rfl⟩ := mem_map.mp hy
        rw [kept, kept] at h
        exact congrArg e (f.injective h)
      · exact (sep i y hy h).elim
    · by_cases hy : y ∈ univ.map e
      · obtain ⟨j, _, rfl⟩ := mem_map.mp hy
        exact (sep j x hx h.symm).elim
      · rw [fresh x hx, fresh y hy] at h
        exact Fin.ext (congrArg Prod.snd h)
  exact ⟨⟨pos, inj⟩, Function.Embedding.ext kept, fresh⟩

variable [DecidableEq G] [LinearOrder J] {T : Diagram ℕ (Finset G × ℕ)}
  {I : Finset ℕ} {f : Fin n ↪ Finset G × ℕ} {l : Fin n → Mark J}

/-- Complete to the prescribed size, with exactly the new points on support `s`. -/
theorem Cover.finish_fresh (d : Cover T I f l) (large : 1 < n)
    (hr : 1 < s.card) (face : Finset G → Finset (Finset G × ℕ))
    (pad : ∀ t ⊂ s, (face t).card = faceSize t.card)
    (cover : T.carrier I = s.ssubsets.biUnion face)
    (old : ∀ x ∈ T.carrier I, x.1 ⊂ s) :
    ∃ Q, ∃ k : Keep d.pieces.stage Q, ∃ g : Fin Q.n ↪ Finset G × ℕ,
      ∃ U : Diagram ℕ (Finset G × ℕ), ∃ H, ∃ c : Layout Q g U H,
        Q.n = faceSize s.card ∧ Built k ∧ Growth d.layout c k ∧
        Admissible c.block ∧ Labelled c.block Q.l ∧
        (∀ i, c.block.grade (mask Q.l i) = T.grade I ((mask l i).map f)) ∧
        (last l = ∅ → last Q.l = ∅) ∧
        ∀ y ∉ univ.map k.f, (g y).1 = s := by
  have le : n ≤ boundaryBound s.card := by
    have h := boundary_le face pad
    rwa [← cover, ← d.points, card_map, card_univ, Fintype.card_fin] at h
  obtain ⟨Q, k, hist, adm, sz⟩ := pad_bounded d.pieces.stage large
    ⟨0, Nat.zero_lt_of_lt large⟩ le (enough hr)
  have small (i) : (f i).1 ⊂ s := by
    apply old
    rw [← d.points]
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  obtain ⟨g, eq, fresh⟩ := extend_coordinates_fresh k.f f small
  obtain ⟨U, H, c, grow⟩ := hist.realize d.layout eq
  refine ⟨Q, k, g, U, H, c, sz, hist, grow, c.admissible adm, c.labelled, ?_,
    hist.departs, fun y hy => congrArg Prod.fst (fresh y hy)⟩
  intro i
  exact (grow.grades i).trans (d.pieces.agree.grade ((mask l i).map f)).symm

end
end VCSimpler.FO.Unsigned.FaceBoundary
