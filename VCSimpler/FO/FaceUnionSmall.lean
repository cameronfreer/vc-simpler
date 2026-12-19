module

public import VCSimpler.FO.FaceUnionSystem
public import VCSimpler.FO.FaceUnionBase

/-! # The empty and singleton steps in the induction on faces

An earlier face of a singleton can have an arbitrary presentation of
the empty face. Positivity of the piece supports rules out even a
piece with no points in that presentation.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset
open scoped Classical

variable {G J : Type} [DecidableEq G] [LinearOrder J] {s : Finset G} {round : G → J}
  {p q : Patch (Finset G × ℕ) J} {F : Finset G → Patch (Finset G × ℕ) J}

/-- A patch of size zero has no pieces, since a tag must use a generator. -/
theorem Good.tags_of_size_zero (g : Good round s p) (zero : p.n = 0) : p.tags = ∅ := by
  have eq : s = ∅ := card_eq_zero.mp
    (faceSize_mono.injective (show faceSize s.card = faceSize 0 from g.size.symm.trans zero))
  subst s
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨z,hz⟩ := g.positive x hx
  exact notMem_empty z (g.codes x hx hz)

private theorem small_empty_sub (g : Good round ∅ p) : p.Sub q := by
  have zero : p.n = 0 := g.size
  have pts : p.pts = ∅ := by
    apply card_eq_zero.mp
    rw [Patch.pts,← p.points,card_map,card_univ,Fintype.card_fin,zero]
  have tags := g.tags_of_size_zero zero
  have noPoint : ∀ x ∈ p.pts, False := by simp [pts]
  refine ⟨by rw [pts]; exact empty_subset _,by rw [pts]; exact q.empty,
    ⟨?_,?_,?_⟩,fun x hx => (noPoint x hx).elim,?_⟩
  · intro B b
    rw [pts] at b
    rw [subset_empty.mp b]
    exact iff_of_true p.empty q.empty
  · intro B b
    rw [pts] at b
    rw [subset_empty.mp b,p.T.data.empty,q.T.data.empty]
  · exact fun _ b x hx => (noPoint x (b hx)).elim
  · intro u hu
    have hit : p.code u ∈ p.tags := mem_image_of_mem p.code hu
    rw [tags] at hit
    exact (notMem_empty _ hit).elim

private theorem small_below_seed (g : Good round ∅ p) (z : G) :
    Below ∅ p (seedPatch (seed z) (round z)) := by
  have off : ¬ (seed z).1 ⊆ ∅ := fun h => notMem_empty z (h (mem_singleton_self z))
  refine ⟨small_empty_sub g,?_,?_⟩
  · intro x hx sub
    rw [pts_seed] at hx
    exact (off (mem_singleton.mp hx ▸ sub)).elim
  · intro x hx sub
    rw [tags_seed] at hx
    exact (off (mem_singleton.mp hx ▸ sub)).elim

private theorem small_good_empty (round : G → J) :
    Good round ∅ (emptyPatch (Finset G × ℕ) J) := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp

private theorem small_good_seed (round : G → J) (z : G) :
    Good round {z} (seedPatch (seed z) (round z)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [card_singleton]; rfl
  · rw [pts_seed]
    intro x hx
    rw [mem_singleton.mp hx]
    exact Subset.refl _
  · rw [tags_seed]
    intro x hx
    rw [mem_singleton.mp hx]
    exact Subset.refl _
  · rw [tags_seed]
    intro x hx
    rw [mem_singleton.mp hx]
    exact singleton_nonempty _
  · exact fun _ _ => nofun
  · intro y hy
    rw [mem_singleton.mp hy]
    exact ⟨rfl,0,mem_singleton_self _,singleton_pred _ _,singleton_cell _⟩

/-- The first two steps use only goodness of the proper faces. The
inclusion parameter gives the same interface as the larger steps. -/
theorem small_step (good : ∀ t ⊂ s, Good round t (F t))
    (sub : ∀ u ⊂ s, ∀ t ⊆ u, Below t (F t) (F u)) (h : s.card ≤ 1) :
    ∃ p, Good round s p ∧ (∀ t ⊂ s, Below t (F t) p) ∧ Older s p F := by
  -- The only proper face that can occur is empty, with no pieces to compare.
  have _ := sub
  have older (q : Patch (Finset G × ℕ) J) : Older s q F :=
    fun lt => (Nat.not_lt_of_ge h lt).elim
  rcases h.eq_or_lt with one | zero
  · obtain ⟨z,rfl⟩ := card_eq_one.mp one
    refine ⟨_,small_good_seed round z,?_,older _⟩
    intro t lt
    have eq : t = ∅ := card_eq_zero.mp (by have := card_lt_card lt; omega)
    subst t
    exact small_below_seed (good ∅ lt) z
  · have eq : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    exact ⟨_,small_good_empty round,fun t lt => (lt.2 (empty_subset t)).elim,older _⟩

end VCSimpler.FO.Unsigned.FaceBoundary
