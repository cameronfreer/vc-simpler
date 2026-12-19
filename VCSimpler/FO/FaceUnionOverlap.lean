module

public import VCSimpler.FO.FaceUnionSystem
public import VCSimpler.FO.FaceUnionPasting
public import VCSimpler.FO.FaceUnionRestrict

/-! # Intersections of proper faces before completing their union -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset

variable {G J : Type} [DecidableEq G] [LinearOrder J] {s : Finset G}
    {round : G → J} {F : Finset G → Patch (Finset G × ℕ) J}
    (good : ∀ t ⊂ s, Good round t (F t))
    (sub : ∀ u ⊂ s, ∀ t ⊆ u, Below t (F t) (F u))

include good sub

/-- A boundary point belongs to every proper face containing its support. -/
theorem point_back {t : Finset G} (ht : t ⊂ s) {x : Finset G × ℕ}
    (hx : x ∈ s.ssubsets.biUnion (fun u => (F u).pts)) (small : x.1 ⊆ t) :
    x ∈ (F t).pts := by
  obtain ⟨u, hu, xu⟩ := mem_biUnion.mp hx
  have us := mem_ssubsets.mp hu
  have inside := subset_inter ((good u us).points x xu) small
  have hit := (sub u us (u ∩ t) inter_subset_left).points x xu inside
  exact (sub t ht (u ∩ t) inter_subset_right).toSub.sub hit

/-- Piece codes reflect support on the boundary just as points do. -/
theorem code_back {t : Finset G} (ht : t ⊂ s) {x : Finset G × ℕ}
    (hx : x ∈ s.ssubsets.biUnion (fun u => (F u).tags)) (small : x.1 ⊆ t) :
    x ∈ (F t).tags := by
  obtain ⟨u, hu, xu⟩ := mem_biUnion.mp hx
  have us := mem_ssubsets.mp hu
  have inside := subset_inter ((good u us).codes x xu) small
  have hit := (sub u us (u ∩ t) inter_subset_left).codes x xu inside
  exact (sub t ht (u ∩ t) inter_subset_right).toSub.tags hit

/-- Compare each pair through its intersection, which is already a proper face. -/
theorem paste_proper : Nonempty (Pasting s.ssubsets F) := by
  apply paste
  intro u hu t ht
  have us := mem_ssubsets.mp hu
  have ts := mem_ssubsets.mp ht
  have a := sub u us (u ∩ t) inter_subset_left
  have b := sub t ts (u ∩ t) inter_subset_right
  have pts : (F (u ∩ t)).pts = (F u).pts ∩ (F t).pts := by
    refine Subset.antisymm (subset_inter a.toSub.sub b.toSub.sub) ?_
    intro x hx
    obtain ⟨xu, xt⟩ := mem_inter.mp hx
    exact a.points x xu (subset_inter ((good u us).points x xu) ((good t ts).points x xt))
  have tags : (F (u ∩ t)).tags = (F u).tags ∩ (F t).tags := by
    refine Subset.antisymm (subset_inter a.toSub.tags b.toSub.tags) ?_
    intro x hx
    obtain ⟨xu, xt⟩ := mem_inter.mp hx
    exact a.codes x xu (subset_inter ((good u us).codes x xu) ((good t ts).codes x xt))
  obtain ⟨part, same, mark, piece, shared⟩ := Patch.compatible_of_sub a.toSub b.toSub pts tags
  exact ⟨part, same, mark, piece, shared⟩

end VCSimpler.FO.Unsigned.FaceBoundary
