module

public import VCSimpler.FO.FaceUnionCover
public import VCSimpler.FO.FaceUnionSystem

/-! # Size and strictness of the union of proper faces -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset

variable {G J : Type} [DecidableEq G] [LinearOrder J] {s : Finset G}
  {round : G → J} {F : Finset G → Patch (Finset G × ℕ) J}

private theorem proper_seed_mem (good : ∀ t ⊂ s, Good round t (F t))
    (large : 1 < s.card) {z : G} (hz : z ∈ s) :
    seed z ∈ s.ssubsets.biUnion (fun u => (F u).pts) := by
  have hs : ({z} : Finset G) ⊂ s := by
    refine ⟨singleton_subset_iff.mpr hz, fun h => large.not_ge ?_⟩
    simpa only [card_singleton] using card_le_card h
  exact mem_biUnion.mpr ⟨{z}, mem_ssubsets.mpr hs,
    (good _ hs).seed_mem (mem_singleton_self z)⟩

/-- Every proper face misses a generator whose seed occurs on the boundary. -/
theorem proper_strict (good : ∀ t ⊂ s, Good round t (F t)) (large : 1 < s.card) :
    ∀ t ∈ s.ssubsets, (F t).pts ⊂ s.ssubsets.biUnion (fun u => (F u).pts) := by
  intro t ht
  have ts := mem_ssubsets.mp ht
  obtain ⟨z, hz, miss⟩ := (ssubset_iff_of_subset ts.1).mp ts
  refine ⟨subset_biUnion_of_mem (fun u => (F u).pts) ht, fun rev => miss ?_⟩
  exact (good t ts).points _ (rev (proper_seed_mem good large hz)) (mem_singleton_self z)

theorem proper_cover (good : ∀ t ⊂ s, Good round t (F t)) (large : 1 < s.card)
    (a : Pasting s.ssubsets F) : Cover a.T a.I a.f (a.mark ∘ a.f) := by
  have ne : s.Nonempty := card_pos.mp (Nat.zero_lt_of_lt large)
  exact a.cover ⟨∅, mem_ssubsets.mpr ne.empty_ssubset⟩ (proper_strict good large)

/-- The distinct generator seeds survive in the pasted enumeration. -/
theorem proper_large (good : ∀ t ⊂ s, Good round t (F t)) (large : 1 < s.card)
    (a : Pasting s.ssubsets F) : 1 < a.n := by
  have le : s.card ≤ (s.ssubsets.biUnion (fun u => (F u).pts)).card := by
    refine card_le_card_of_injOn seed (fun _ hz => proper_seed_mem good large hz) ?_
    intro x _ y _ eq
    exact Finset.singleton_inj.mp (congrArg Prod.fst eq)
  rw [← a.points, card_map, card_univ, Fintype.card_fin] at le
  exact large.trans_le le

private theorem patch_pts_card (p : Patch (Finset G × ℕ) J) : p.pts.card = p.n := by
  simpa only [card_map, card_univ, Fintype.card_fin] using (congrArg Finset.card p.points).symm

/-- Containment in the union alone bounds the size of any enumerated patch. -/
theorem proper_bound (good : ∀ t ⊂ s, Good round t (F t)) (p : Patch (Finset G × ℕ) J)
    (incl : p.pts ⊆ s.ssubsets.biUnion (fun u => (F u).pts)) :
    p.n ≤ boundaryBound s.card := by
  rw [← patch_pts_card p]
  exact (card_le_card incl).trans (boundary_le (fun u => (F u).pts)
    (fun t ht => (patch_pts_card (F t)).trans (good t ht).size))

end VCSimpler.FO.Unsigned.FaceBoundary
