module

public import VCSimpler.FO.FaceUnionPatch
public import VCSimpler.FO.FaceUnionSub

/-! # Compatibility of two patches on a common subpatch -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary.Patch

open Finset

variable {X J : Type} [DecidableEq X] [LinearOrder J] {p q r : Patch X J}

/-- The point intersection determines the common data and supplies a shared cell
at each common point. The tag intersection identifies every shared piece. -/
theorem compatible_of_sub (a : r.Sub p) (b : r.Sub q)
    (pts : r.pts = p.pts ∩ q.pts) (tags : r.tags = p.tags ∩ q.tags) :
    p.T.data.part (p.pts ∩ q.pts) ∧ Union.SameOn p.T.data q.T.data (p.pts ∩ q.pts) ∧
    (∀ x ∈ p.pts, x ∈ q.pts → p.mark x = q.mark x) ∧
    (∀ u ∈ p.I, ∀ v ∈ q.I, p.code u = q.code v →
      p.T.cell u = q.T.cell v ∧ (p.T.pred u).image p.code = (q.T.pred v).image q.code) ∧
    (∀ x ∈ p.pts, x ∈ q.pts → ∃ u ∈ p.I, ∃ v ∈ q.I,
      p.code u = q.code v ∧ x ∈ p.T.cell u) := by
  have common {x : X} (hp : x ∈ p.pts) (hq : x ∈ q.pts) : x ∈ r.pts :=
    pts.symm ▸ mem_inter.mpr ⟨hp, hq⟩
  rw [← pts]
  refine ⟨a.part, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun B h => (a.same.part B h).symm.trans (b.same.part B h),
      fun B h => (a.same.grade B h).symm.trans (b.same.grade B h),
      fun B h x hx => (a.same.row B h x hx).symm.trans (b.same.row B h x hx)⟩
  · intro x hp hq
    exact (a.mark x (common hp hq)).symm.trans (b.mark x (common hp hq))
  · intro u hu v hv eq
    have tag : p.code u ∈ r.tags := by
      rw [tags, mem_inter]
      exact ⟨mem_image_of_mem _ hu, mem_image.mpr ⟨v, hv, eq.symm⟩⟩
    obtain ⟨w, hw, hit⟩ := mem_image.mp tag
    obtain ⟨i, hi, ci, celli, predi⟩ := a.piece w hw
    obtain ⟨j, hj, cj, cellj, predj⟩ := b.piece w hw
    have iu : i = u := p.inj hi hu (ci.symm.trans hit)
    have jv : j = v := q.inj hj hv (cj.symm.trans (hit.trans eq))
    subst i j
    exact ⟨celli.symm.trans cellj, predi.symm.trans predj⟩
  · intro x hp hq
    obtain ⟨w, hw, hx⟩ := mem_biUnion.mp (common hp hq)
    obtain ⟨u, hu, cu, cell, _⟩ := a.piece w hw
    obtain ⟨v, hv, cv, _, _⟩ := b.piece w hw
    exact ⟨u, hu, v, hv, cu.symm.trans cv, cell ▸ hx⟩

end VCSimpler.FO.Unsigned.FaceBoundary.Patch
