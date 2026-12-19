module

public import VCSimpler.FO.FaceShape

/-! # Named subblocks and restriction of their local keys -/

@[expose] public section

namespace VCSimpler.FO.FacePool.Shape

open Finset Unsigned

namespace Names

variable {G X I Y : Type} [DecidableEq X] [DecidableEq I] [DecidableEq Y]
  {F : FaceFamily G X} {q : G → I} (z : Names F q Y)
  {s t : Finset G} {A B : Finset Y} {y : Y}

theorem inside (h : A ∈ z.parts s) : A ⊆ z.points s := by
  obtain ⟨U, sub, _, rfl⟩ := z.mem_parts.mp h
  exact image_mono z.name sub

theorem single (h : y ∈ z.points s) : {y} ∈ z.parts s := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp h
  refine z.mem_parts.mpr ⟨{x}, singleton_subset_iff.mpr hx, ?_, image_singleton _ _⟩
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  simpa only [map_singleton] using
    (F.atlas.part_map (F.chart s) {i}).mp ((F.adm s).laws.single i)

/-- Only intersection needs injectivity of the names on this transversal. -/
theorem inter (hs : Full q s) (ha : A ∈ z.parts s) (hb : B ∈ z.parts s) :
    A ∩ B ∈ z.parts s := by
  obtain ⟨U, su, hu, rfl⟩ := z.mem_parts.mp ha
  obtain ⟨V, sv, hv, rfl⟩ := z.mem_parts.mp hb
  refine z.mem_parts.mpr ⟨U ∩ V, inter_subset_left.trans su, F.atlas.inter hu hv,
    image_inter_of_injOn U V ((z.inj s hs).mono ?_)⟩
  exact Set.union_subset su sv

variable {u v : Finset I}

theorem restrict (h : z.key s u = z.key t u) (sub : v ⊆ u) :
    z.key s v = z.key t v := by
  ext A
  rw [key, key, mem_filter, mem_filter]
  refine and_congr_left fun hv => ?_
  have e := congrArg (fun W => A ∈ W) h
  simp only [key, mem_filter, hv.trans sub, and_true] at e
  exact Iff.of_eq e

theorem localPart (h : z.key s (A.biUnion z.supp) = z.key t (A.biUnion z.supp))
    (ha : A ∈ z.parts s) : A ∈ z.parts t := by
  have m : A ∈ z.key s (A.biUnion z.supp) := mem_filter.mpr ⟨ha, Subset.refl _⟩
  rw [h] at m
  exact (mem_filter.mp m).1

end Names
end VCSimpler.FO.FacePool.Shape
