module

public import VCSimpler.FO.FaceUnionSystem
public import VCSimpler.FO.FaceUnionCover

/-! # Supports of the points and piece names introduced by completion -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n m : ℕ}
variable {G : Type} [DecidableEq G]
  {s t : Finset G} {p q : Patch (Finset G × ℕ) J}

variable {F : Finset G → Patch (Finset G × ℕ) J} {round : G → J}

/-- The completed face contains all its predecessors. Anything added
in this step has the full set of generators as its support. -/
structure Next (s : Finset G) (F : Finset G → Patch (Finset G × ℕ) J)
    (p : Patch (Finset G × ℕ) J) : Prop where
  size : p.n = faceSize s.card
  dep : ∀ x ∈ p.pts, p.mark x ≠ none
  sub : ∀ t ⊂ s, (F t).Sub p
  points : ∀ x ∈ p.pts, x ∈ s.ssubsets.biUnion (fun u => (F u).pts) ∨ x.1 = s
  codes : ∀ x ∈ p.tags, x ∈ s.ssubsets.biUnion (fun u => (F u).tags) ∨ x.1 = s

namespace Pasting
variable (a : Pasting s.ssubsets F) (good : ∀ t ⊂ s, Good round t (F t))
include good

theorem old_points (x) (h : x ∈ a.T.carrier a.I) : x.1 ⊂ s := by
  rw [a.carrier] at h
  obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h
  exact Finset.ssubset_of_subset_of_ssubset
    ((good _ (mem_ssubsets.mp hu)).points _ hx) (mem_ssubsets.mp hu)

theorem no_last : last (a.mark ∘ a.f) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have h : a.f x ∈ s.ssubsets.biUnion (fun u => (F u).pts) := by
    rw [← a.points]; exact mem_map_of_mem _ (mem_univ x)
  obtain ⟨t,ht,mem⟩ := mem_biUnion.mp h
  exact (good t (mem_ssubsets.mp ht)).dep _ mem
    ((a.marks t ht _ mem).trans (mem_filter.mp hx).2)

theorem extend_code {H : Finset ℕ}  :
    ∃ r : ℕ → Finset G × ℕ, Set.InjOn r ↑H ∧ (∀ i ∈ a.I, r i = a.code i) ∧
      ∀ x ∈ H.image r, x ∈ s.ssubsets.biUnion (fun u => (F u).tags) ∨ x.1 = s := by
  let r (i : ℕ) := if i ∈ a.I then a.code i else (s,i)
  have old (i) (hi : i ∈ a.I) :
      r i ∈ s.ssubsets.biUnion (fun u => (F u).tags) ∧ (r i).1 ⊂ s := by
    obtain ⟨t,ht,m⟩ := a.index hi
    obtain ⟨u,hu,rfl⟩ := mem_map.mp m
    have hit : r (a.e t u) ∈ (F t).tags := by
      rw [show r (a.e t u) = (F t).code u from
        (ite_eq_left hi).trans (a.codes t ht u hu)]
      exact mem_image_of_mem _ hu
    exact ⟨mem_biUnion.mpr ⟨t,ht,hit⟩, Finset.ssubset_of_subset_of_ssubset
      ((good t (mem_ssubsets.mp ht)).codes _ hit) (mem_ssubsets.mp ht)⟩
  have sep (i j) (hi : i ∈ a.I) (hj : j ∉ a.I) : r i ≠ r j := by
    intro e
    have lt := (old i hi).2
    rw [e,show r j = (s,j) from ite_eq_right hj] at lt
    exact lt.2 (Subset.refl _)
  refine ⟨r,?_,fun i hi => ite_eq_left hi,?_⟩
  · intro i _ j _ eq
    by_cases hi : i ∈ a.I
    · by_cases hj : j ∈ a.I
      · exact a.inj hi hj (by simpa only [r,ite_eq_left hi,ite_eq_left hj] using eq)
      exact (sep i j hi hj eq).elim
    by_cases hj : j ∈ a.I
    · exact (sep j i hj hi eq.symm).elim
    rw [show r i = (s,i) from ite_eq_right hi,show r j = (s,j) from ite_eq_right hj] at eq
    exact congrArg Prod.snd eq
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    by_cases hi : i ∈ a.I
    · exact .inl (old _ hi).1
    exact .inr (congrArg Prod.fst (show r i = (s,i) from ite_eq_right hi))

end Pasting
end
end VCSimpler.FO.Unsigned.FaceBoundary
