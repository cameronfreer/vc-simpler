module

public import VCSimpler.FO.FaceUnionFamily
public import VCSimpler.FO.FaceShapeTrace

/-! # Traces of assembled faces on their proper subfaces -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset FacePool.Shape
noncomputable section

variable {G J : Type} [DecidableEq G] [LinearOrder J]

private theorem trace_filter {X : Type} [DecidableEq X] (H : FaceFamily G X)
    (s : Finset G) (A : Finset (Fin (H.size s))) :
    A.map (H.pos s) ∩ s.ssubsets.biUnion (pts H) =
      (A.map (H.pos s)).filter (fun x => H.support x ≠ s) := by
  ext x
  rw [mem_inter,mem_filter,mem_biUnion]
  refine and_congr_right fun hx => ?_
  have hs := (H.mem s x).mp (map_subset_map.mpr (subset_univ A) hx)
  constructor
  · rintro ⟨t,ht,h⟩ eq
    exact (mem_ssubsets.mp ht).2 (eq ▸ (H.mem t x).mp h)
  · exact fun ne => ⟨_,mem_ssubsets.mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hs,ne⟩),
      (H.mem _ x).mpr (Subset.refl _)⟩

variable (F : Finset G → Patch (Finset G × ℕ) J) (round : G → J)
  (good : ∀ s, Good round s (F s))
  (sub : ∀ s t, s ⊆ t → Below s (F s) (F t))

/-- In the common coordinates the boundary trace keeps exactly the old points. -/
theorem assembled_boundary_map (s : Finset G) (A : Finset (Fin (F s).n)) :
    (A.map ((assembled F round good sub).pos s) ∩
        s.ssubsets.biUnion (pts (assembled F round good sub))).map
      (⟨Subtype.val,Subtype.val_injective⟩ : AssembledPoint F ↪ Finset G × ℕ) =
      (A.map (F s).f).filter (fun x => x.1 ≠ s) := by
  rw [trace_filter (assembled F round good sub) s A,
    ← assembled_map_val F round good sub s A,filter_map]
  rfl

/-- A patch witness for the old points gives the smaller face and its part
in the enumerated family. -/
theorem assembled_traces (old : ∀ s, Older s (F s) F) :
    FacePool.Shape.Traces (assembled F round good sub) := by
  intro s large A part small
  change Finset (Fin (F s).n) at A
  have lt : A.map (F s).f ⊂ (F s).pts := by
    rw [Patch.pts,← (F s).points]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨map_subset_map.mpr (subset_univ A),?_⟩
    intro eq
    have same := congrArg Finset.card eq
    rw [card_map,card_map,card_univ,Fintype.card_fin] at same
    exact small.ne same
  obtain ⟨t,ht,cov,b⟩ := old s large (A.map (F s).f) part lt
  rw [Patch.pts,← (F t).points] at cov
  obtain ⟨B,_,eq⟩ := subset_map_iff.mp cov
  refine ⟨t,ht,B,?_,?_⟩
  · change (F t).T.data.part (B.map (F t).f)
    rwa [← eq]
  apply map_injective (⟨Subtype.val,Subtype.val_injective⟩ :
    AssembledPoint F ↪ Finset G × ℕ)
  exact (assembled_boundary_map F round good sub s A).trans
    (eq.trans (assembled_map_val F round good sub t B).symm)

end
end VCSimpler.FO.Unsigned.FaceBoundary
