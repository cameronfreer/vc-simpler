module

public import VCSimpler.FO.FaceShape

/-! # Faces and their sizes in common point coordinates -/

@[expose] public section

namespace VCSimpler.FO.FacePool.Shape

open Finset Unsigned
open scoped Classical

namespace Names

variable {G X I Y : Type} [DecidableEq I] [DecidableEq Y]
    {F : FaceFamily G X} {q : G → I} (z : Names F q Y) {s : Finset G}

/-- Restricting the support of names selects exactly the corresponding generator face. -/
theorem points_filter_eq (s : Finset G) (u : Finset I) :
    (z.points s).filter (fun x => z.supp x ⊆ u) =
      z.points (s.filter fun g => q g ∈ u) := by
  rw [points,points,filter_image]
  apply congrArg (fun A : Finset X => A.image z.name)
  ext x
  simp only [mem_filter,pts,F.mem,z.span]
  constructor
  · rintro ⟨a,b⟩ g hg
    exact mem_filter.mpr ⟨a hg,b (mem_image_of_mem q hg)⟩
  · intro h
    refine ⟨h.trans (filter_subset _ _),?_⟩
    intro i hi
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (h hg)).2

private theorem pts_filter_sub (F : FaceFamily G X) (s : Finset G) (u : Finset I) (q : G → I) :
    pts F (s.filter fun g => q g ∈ u) ⊆ pts F s :=
  fun x hx => (F.mem s x).mpr (((F.mem _ x).mp hx).trans (filter_subset _ _))

/-- The full transversal argument matches the interface of `padded`.
Face membership itself holds for every generator set. -/
theorem faces [DecidableEq X] (_hs : Full q s) (u : Finset I) :
    (z.points s).filter (fun x => z.supp x ⊆ u) ∈ z.parts s := by
  rw [z.points_filter_eq, z.mem_parts]
  exact ⟨_,pts_filter_sub F s u q,F.atlas.closed (F.chart _),rfl⟩

theorem padded [DecidableEq X] [DecidableEq G] (H : Shape F) (hs : Full q s) (u : Finset I) :
    ((z.points s).filter (fun x => z.supp x ⊆ u)).card = H.size u.card := by
  have n : (s.filter fun g => q g ∈ u).card = u.card := by
    refine card_bij (fun g _ => q g) (fun _ hg => (mem_filter.mp hg).2)
      (fun _ ha _ hb => hs.inj (mem_filter.mp ha).1 (mem_filter.mp hb).1) ?_
    intro i hi
    obtain ⟨g,hg,rfl⟩ := hs.onto i
    exact ⟨g,mem_filter.mpr ⟨hg,hi⟩,rfl⟩
  have inj := (z.inj s hs).mono (show (↑(pts F (s.filter fun g => q g ∈ u)) : Set X) ⊆
    ↑(pts F s) from pts_filter_sub F s u q)
  rw [z.points_filter_eq,points,card_image_of_injOn inj,pts,card_map,card_univ,
    Fintype.card_fin,H.padded,n]

end Names
end VCSimpler.FO.FacePool.Shape
