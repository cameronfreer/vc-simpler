module

public import VCSimpler.FO.FaceUnionBounds
public import VCSimpler.FO.FaceUnionKeep
public import VCSimpler.FO.FaceUnionOlder
public import VCSimpler.FO.FaceBoundaryFresh

/-! # Completing the boundary and assigning the new support -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n m : ℕ}
variable {G : Type} [DecidableEq G]
  {s t : Finset G} {p q : Patch (Finset G × ℕ) J}

variable {F : Finset G → Patch (Finset G × ℕ) J} {round : G → J}

open Completion FaceCompletion

/-- Extend an entire compatible boundary at once. The ordinals on
the old points do not enter the choice of the new size. -/
theorem grow_boundary (good : ∀ t ⊂ s, Good round t (F t)) (large : 1 < s.card)
    (a : Pasting s.ssubsets F) :
    ∃ p, Next s F p ∧ Older s p F := by
  have d := proper_cover good large a
  have pad (t) (ht : t ⊂ s) : (F t).pts.card = faceSize t.card := by
    change ((F t).T.carrier (F t).I).card = _
    rw [← (F t).points,card_map,card_univ,Fintype.card_fin,(good t ht).size]
  obtain ⟨Q,k,g,U,H,c,size,hist,grow,adm,_,_,dep,fresh⟩ :=
    d.finish_fresh (proper_large good large a) large (fun u => (F u).pts) pad a.carrier
      (a.old_points good)
  obtain ⟨code,inj,keep,tags⟩ := a.extend_code (H := H) good
  let mark := Function.extend g Q.l (fun _ => none)
  have lab : mark ∘ g = Q.l := funext fun i => g.injective.extend_apply Q.l (fun _ => none) i
  let p := storePatch c adm code inj mark lab
  have hit : p.pts = univ.map g := c.cover.symm
  have old := growth_older a d grow hist (p := p) hit
    (storePatch_enumerate c adm code inj mark lab) (a.old_points good) fresh
  refine ⟨p,⟨size,?_,?_,?_,tags⟩,old⟩
  · intro x hx
    rw [hit] at hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    intro h
    have mem : i ∈ last Q.l :=
      mem_filter.mpr ⟨mem_univ _,(congrFun lab i).symm.trans h⟩
    rw [dep (a.no_last good)] at mem
    exact notMem_empty _ mem
  · intro t ht
    have h := mem_ssubsets.mpr ht
    exact a.grown_sub d grow adm code inj mark lab keep h (by
      rw [a.carrier]; exact proper_strict good large t h)
  intro x hx
  rw [hit] at hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  by_cases hi : i ∈ univ.map k.f
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    left
    rw [← a.points]
    exact mem_map.mpr ⟨j,mem_univ _,(DFunLike.congr_fun grow.points j).symm⟩
  exact .inr (fresh _ hi)

end
end VCSimpler.FO.Unsigned.FaceBoundary
