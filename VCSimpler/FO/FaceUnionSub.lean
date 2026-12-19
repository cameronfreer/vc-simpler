module

public import VCSimpler.FO.FaceUnionPatch

/-! # Inclusion of completed patches in common point coordinates -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset UnsignedCode

namespace Patch

variable {X J : Type} [DecidableEq X] [LinearOrder J]

/-- A closed inclusion preserving the point labels and the pieces, with
predecessors compared by code independently of the local numbering. -/
structure Sub (p q : Patch X J) : Prop where
  sub : p.pts ⊆ q.pts
  part : q.T.data.part p.pts
  same : Union.SameOn p.T.data q.T.data p.pts
  mark : ∀ x ∈ p.pts, p.mark x = q.mark x
  piece : ∀ u ∈ p.I, ∃ v ∈ q.I, p.code u = q.code v ∧ p.T.cell u = q.T.cell v ∧
    (p.T.pred u).image p.code = (q.T.pred v).image q.code

namespace Sub

theorem refl (p : Patch X J) : Sub p p :=
  ⟨Subset.refl _, p.whole, ⟨fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩,
    fun _ _ => rfl, fun u hu => ⟨u, hu, rfl, rfl, rfl⟩⟩

variable {p q r : Patch X J}

theorem trans (h : Sub p q) (k : Sub q r) : Sub p r := by
  refine ⟨h.sub.trans k.sub, (k.same.part _ h.sub).mp h.part, h.same.trans ?_,
    fun x hx => (h.mark x hx).trans (k.mark x (h.sub hx)), ?_⟩
  · exact ⟨fun B b => k.same.part B (b.trans h.sub),
      fun B b => k.same.grade B (b.trans h.sub),
      fun B b => k.same.row B (b.trans h.sub)⟩
  · intro u hu
    obtain ⟨v, hv, code, cell, pred⟩ := h.piece u hu
    obtain ⟨w, hw, code', cell', pred'⟩ := k.piece v hv
    exact ⟨w, hw, code.trans code', cell.trans cell', pred.trans pred'⟩

theorem tags (h : Sub p q) : p.tags ⊆ q.tags := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, e, _, _⟩ := h.piece u hu
  exact mem_image.mpr ⟨v, hv, e.symm⟩

/-- Factor the smaller enumeration through the larger one. Its image
is closed and the induced table agrees on every mask. -/
theorem embedding (h : Sub p q) :
    ∃ i : Embedding (enumerate p.T.data p.f) (enumerate q.T.data q.f),
      i.toEmbedding.trans q.f = p.f := by
  have sub : univ.map p.f ⊆ univ.map q.f := by
    rw [p.points, q.points]
    exact h.sub
  obtain ⟨g, eq⟩ := Atlas.factor sub
  have closed : (enumerate q.T.data q.f).part (univ.map g) := by
    change q.T.data.part ((univ.map g).map q.f)
    rw [map_map, eq, p.points]
    exact h.part
  have table : enumerate p.T.data p.f = (enumerate q.T.data q.f).pullback g := by
    rw [h.same.enumerate_eq p.f p.points, ← eq]
    simp only [enumerate, Data.pullback, map_map]
    rfl
  rw [table]
  exact ⟨Embedding.pullback _ g closed, eq⟩

end Sub
end Patch

end VCSimpler.FO.Unsigned.FaceBoundary
