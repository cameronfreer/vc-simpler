module

public import VCSimpler.FO.FaceShape

/-! # Enumerating the names of a full face -/

@[expose] public section

namespace VCSimpler.FO.FacePool.Shape

open Finset Unsigned
open scoped Classical
noncomputable section

namespace Names

variable {G X I Y : Type} [DecidableEq I] {F : FaceFamily G X} {q : G → I} (z : Names F q Y)

/-- The original positions followed by the names, injective on a full face. -/
def enum (s : Finset G) (hs : Full q s) : Fin (F.size s) ↪ Y where
  toFun i := z.name (F.pos s i)
  inj' := by
    intro i j e
    exact (F.pos s).injective (z.inj s hs
      (mem_map_of_mem (F.pos s) (mem_univ i)) (mem_map_of_mem (F.pos s) (mem_univ j)) e)

@[simp] theorem enum_apply (s : Finset G) (hs : Full q s) (i : Fin (F.size s)) :
    z.enum s hs i = z.name (F.pos s i) := rfl

variable [DecidableEq Y]

private theorem enum_map_image (s : Finset G) (hs : Full q s) (B : Finset (Fin (F.size s))) :
    B.map (z.enum s hs) = (B.map (F.pos s)).image z.name := by
  rw [map_eq_image,map_eq_image,image_image]
  rfl

theorem enum_cover (s : Finset G) (hs : Full q s) :
    univ.map (z.enum s hs) = z.points s :=
  z.enum_map_image s hs univ

theorem enum_parts [DecidableEq X] (s : Finset G) (hs : Full q s)
    (B : Finset (Fin (F.size s))) :
    (F.block s).part B ↔ B.map (z.enum s hs) ∈ z.parts s := by
  rw [F.atlas.part_map (F.chart s),z.mem_parts,z.enum_map_image]
  have sub : B.map (F.pos s) ⊆ pts F s := map_subset_map.mpr (subset_univ _)
  constructor
  · intro p
    exact ⟨_,sub,p,rfl⟩
  rintro ⟨A,a,p,eq⟩
  rwa [← (image_eq_image_iff_of_injOn (z.inj s hs) a sub).mp eq]

end Names
end
end VCSimpler.FO.FacePool.Shape
