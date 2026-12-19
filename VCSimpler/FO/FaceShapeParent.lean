module

public import VCSimpler.FO.FaceShape

/-! # Transport of the parent property to named points on a full transversal -/

@[expose] public section

namespace VCSimpler.FO.FacePool.Shape

open Finset Unsigned
open scoped Classical

variable {G X I Y : Type} [DecidableEq G] [DecidableEq X] [DecidableEq I] [DecidableEq Y]
  {F : FaceFamily G X} {q : G → I}

namespace Names

variable (z : Names F q Y)

omit [DecidableEq X] in
private theorem parent_span (B : Finset X) :
    (B.image z.name).biUnion z.supp = (B.biUnion F.support).image q := by
  simp only [image_biUnion,biUnion_image,z.span]

/-- On a full transversal both naming maps are injective on the relevant
sets. The boundary filter therefore selects exactly the names of the
underlying boundary points, and the strict support inclusion survives. -/
theorem parent (H : Shape F) {s : Finset G} (hs : Full q s) {A : Finset Y}
    (a : A ∈ z.parts s) (small : A.card < H.size (A.biUnion z.supp).card) :
    boundaryOf z.supp A ∈ z.parts s ∧
      (boundaryOf z.supp A).biUnion z.supp ⊂ A.biUnion z.supp := by
  obtain ⟨B,sub,part,rfl⟩ := (z.mem_parts).mp a
  have inside : B.biUnion F.support ⊆ s :=
    biUnion_subset.mpr fun x hx => (F.mem s x).mp (sub hx)
  have inj : Set.InjOn z.name (↑B) :=
    fun _ hx _ hy => z.inj s hs (sub hx) (sub hy)
  have spanInj : Set.InjOn q (↑(B.biUnion F.support)) :=
    fun _ hx _ hy => hs.inj (inside hx) (inside hy)
  rw [z.parent_span,card_image_of_injOn inj,card_image_of_injOn spanInj] at small
  obtain ⟨closed,strict⟩ := H.parent B part small
  have boundary : boundaryOf z.supp (B.image z.name) =
      (boundaryOf F.support B).image z.name := by
    unfold boundaryOf
    rw [z.parent_span,filter_image]
    apply congrArg (Finset.image z.name)
    apply filter_congr
    intro x hx
    rw [z.span]
    exact not_congr (image_eq_image_iff_of_injOn hs.inj ((F.mem s x).mp (sub hx)) inside)
  rw [boundary,z.parent_span,z.parent_span]
  refine ⟨z.mem_parts.mpr ⟨_,(filter_subset _ B).trans sub,closed,rfl⟩,
    image_subset_image strict.1,fun rev => strict.2 ?_⟩
  exact (image_subset_image_iff_of_injOn hs.inj inside (strict.1.trans inside)).mp rev

end Names
end VCSimpler.FO.FacePool.Shape
