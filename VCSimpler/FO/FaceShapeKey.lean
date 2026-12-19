module

public import VCSimpler.FO.FaceShape

/-! # Agreement of the key of a point across full faces

On a full face the prefix map reflects containment of supports.
Every part contributing to the key of a point therefore lies in the
smallest face of that point and is available in every face containing it.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool.Shape

open Finset Unsigned
open scoped Classical

namespace Names

variable {G X I Y : Type} [DecidableEq X] [DecidableEq I] [DecidableEq Y]
  {F : FaceFamily G X} {q : G → I} (z : Names F q Y)
  {s t : Finset G} {x : X}

private theorem key_subset_of_mem (hs : Full q s) (hx : x ∈ pts F s) (hy : x ∈ pts F t) :
    z.key s (z.supp (z.name x)) ⊆ z.key t (z.supp (z.name x)) := by
  intro B hB
  obtain ⟨part,small⟩ := mem_filter.mp hB
  obtain ⟨A,hA,ha,rfl⟩ := z.mem_parts.mp part
  refine mem_filter.mpr ⟨z.mem_parts.mpr ⟨A,?_,ha,rfl⟩,small⟩
  have home : A ⊆ pts F (F.support x) := by
    intro a h
    have sub : z.supp (z.name a) ⊆ z.supp (z.name x) :=
      fun _ hi => small (mem_biUnion.mpr ⟨_,mem_image_of_mem z.name h,hi⟩)
    rw [z.span,z.span] at sub
    apply (F.mem _ _).mpr
    intro i hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp (sub (mem_image_of_mem q hi))
    have ji : j = i := hs.inj ((F.mem s x).mp hx hj) ((F.mem s a).mp (hA h) hi) eq
    exact ji ▸ hj
  exact fun a h => (F.mem t a).mpr (((F.mem _ a).mp (home h)).trans ((F.mem t x).mp hy))

/-- The key at the support of a point is independent of the full face
used to read it. -/
theorem key_eq (hs : Full q s) (ht : Full q t) (hx : x ∈ pts F s) (hy : x ∈ pts F t) :
    z.key s (z.supp (z.name x)) = z.key t (z.supp (z.name x)) :=
  Subset.antisymm (z.key_subset_of_mem hs hx hy) (z.key_subset_of_mem ht hy hx)

end Names
end VCSimpler.FO.FacePool.Shape
