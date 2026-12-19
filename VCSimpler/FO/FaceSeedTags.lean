module

public import VCSimpler.FO.FaceSeedData
public import VCSimpler.FO.FaceWeightCharge

/-! # Birth requests and persistent tags on the prescribed path

All input vertices are original. A transferred edge retains the tags
of its point, and the remaining output vertices lie in the finite slot
set of the next level.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels.Placed
open Finset Unsigned Auxiliary
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)] (h : L.Placed)

/-- All transfers are on the path and the original domain is the entire seed. -/
def birth (n : ℕ) [NeZero n] :
    Auxiliary.FaceWeight.Births n (Base.path n : Base G) Set.univ where
  request _ := ∅
  finite _ := Set.finite_empty
  added a _ _ outside := (outside (Set.subset_univ (Set.range a))).elim
  off_path z ne a r d _ := by
    obtain ⟨_,_,hz,_⟩ := (h.tr n z a r).mp d.1
    exact (ne hz).elim

/-- The two tag maps put the same generator at successive levels. -/
def tags (n : ℕ) [NeZero n] :
    Auxiliary.FaceWeight.Tags n (Base.path n : Base G) Set.univ G where
  src g := put G n (.inr g)
  dst g := put G (n+1) (.inr g)
  inj := (put G n).injective.comp Sum.inr_injective
  common := Set.range fun s : Slot (n+1) => put G (n+1) (.inl s)
  finite := Set.finite_range _
  carries a r d _ := by
    obtain ⟨b,c,_,rfl,rfl,x,hx,src,dst⟩ := (h.tr n _ a r).mp d.1
    rintro _ ⟨j,rfl⟩
    have mem : c j ∈ univ.image c := mem_image_of_mem c (mem_univ j)
    rw [dst] at mem
    simp only [Function.comp_apply]
    cases eq : c j with
    | inl s => exact .inl ⟨s,rfl⟩
    | inr g =>
      rw [eq] at mem
      have tag := (L.tags (Nat.le_succ_of_le hx.1) x g).mp mem
      have old := (L.tags hx.1 x g).mpr tag
      rw [← src] at old
      obtain ⟨i,_,hit⟩ := mem_image.mp old
      exact .inr ⟨g,⟨i,congrArg (put G n) hit⟩,rfl⟩

open Cardinal

private theorem base_card_le (G : Type) [Infinite G] :
    Cardinal.mk (Base G) ≤ Cardinal.mk G := by
  let f : (ℚ ⊕ ℕ) ⊕ (Σ n : ℕ, Vert G (n+1)) → Base G
    | .inl (.inl q) => .ord q
    | .inl (.inr i) => .path i
    | .inr ⟨n,a⟩ => put G (n+1) a
  have onto : Function.Surjective f := by
    rintro (q | i | ⟨n,a,pos⟩)
    · exact ⟨.inl (.inl q),rfl⟩
    · exact ⟨.inl (.inr i),rfl⟩
    · cases n with
      | zero => exact (pos rfl).elim
      | succ n => exact ⟨.inr ⟨n,a⟩,rfl⟩
  have levels : Cardinal.mk (Σ n : ℕ, Vert G (n+1)) = Cardinal.mk G := by
    rw [mk_sigma]
    simp only [Vert,vertex_card,Cardinal.sum_const',mk_nat,aleph0_mul_mk_eq]
  refine (mk_le_of_surjective onto).trans ?_
  rw [mk_sum,lift_id,lift_id,levels]
  exact (Cardinal.add_eq_right (aleph0_le_mk G) (mk_le_aleph0.trans (aleph0_le_mk G))).le

/-- The seed has the size of the infinite generator set even before
interpreting the auxiliary language. -/
theorem base_card (G : Type) [Infinite G] : Cardinal.mk (Base G) = Cardinal.mk G :=
  le_antisymm (base_card_le G) (mk_le_of_injective ((put G 1).injective.comp Sum.inr_injective))

include h in
/-- The first source tag map witnesses the lower bound in a placed seed. -/
theorem card [Infinite G] : Cardinal.mk (Base G) = Cardinal.mk G :=
  le_antisymm (base_card_le G) (mk_le_of_injective (h.tags 1).inj)

end
end VCSimpler.FO.FacePool.Levels.Placed
