module

public import VCSimpler.FO.FaceClone
public import VCSimpler.FO.FaceFamilyAtlas

/-! # Edges on a common vertex set for a supported family of blocks

For each edge keep its ordinary positions and add its actual support as
tags. On any transversal this gives exactly the presentation obtained by
replacing the prefix positions in the finite construction.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset UnsignedCode Auxiliary.DisjointBlock Unsigned
open scoped Classical
noncomputable section

variable {I G V : Type} [DecidableEq V] [DecidableEq G]

namespace Clone

def realize (tag : I ↪ V) (E : Finset V) (U : Finset G) : Finset (V ⊕ G) :=
  ((E.filter fun v => v ∉ Set.range tag).image Sum.inl) ∪ (U.image Sum.inr)

@[simp] theorem tags (tag : I ↪ V) (E : Finset V) (U : Finset G) (g : G) :
    Sum.inr g ∈ realize tag E U ↔ g ∈ U := by simp [realize]

theorem realization (tag : I ↪ V) (key : G → I) (pick : I → G)
    (rep : Function.RightInverse pick key) {U : Finset G} {E : Finset V}
    (present : ∀ g ∈ U, pick (key g) = g)
    (spec : ∀ i, tag i ∈ E ↔ ∃ g ∈ U, key g = i) :
    realize tag E U = E.image (place tag pick) := by
  ext v
  cases v with
  | inl v =>
    simp only [realize,mem_union,mem_image,mem_filter,Sum.inl.injEq,Sum.inr_ne_inl,
      and_false,exists_false,or_false,exists_eq_right]
    constructor
    · rintro ⟨hv,h⟩
      exact ⟨_,hv,ordinary h⟩
    · rintro ⟨w,hw,eq⟩
      by_cases h : w ∈ Set.range tag
      · obtain ⟨i,rfl⟩ := h
        simp at eq
      rw [ordinary h] at eq
      exact Sum.inl.inj eq ▸ (show w ∈ E ∧ w ∉ Set.range tag from ⟨hw,h⟩)
  | inr x =>
    rw [tags,generator tag rep,spec]
    refine ⟨fun h => ⟨⟨x,h,rfl⟩,present x h⟩,?_⟩
    rintro ⟨⟨g,hg,eq⟩,hx⟩
    have e := (present g hg).symm.trans ((congrArg pick eq).trans hx)
    exact e ▸ hg

end Clone

variable {X C : Type} [Fintype I] [DecidableEq I] [Fintype C]
  {n : ℕ} {S : Scheme I C} (hn : S.plan.threshold ≤ n)
  (F : FaceFamily G X) (index : X → Index I C)

/-- The point is represented independently of any larger transversal. -/
def installed (x : X) :=
  Clone.realize (⟨S.tag hn,S.tag_injective hn⟩ : I ↪ _) (S.edge hn (index x)) (F.support x)

@[simp] theorem installed_tag (x : X) (g : G) :
    Sum.inr g ∈ installed hn F index x ↔ g ∈ F.support x := Clone.tags _ _ _ _

theorem installed_presentation {s : Finset G} {parts : Finset (Finset (Fin (F.size s)))}
    (T : View S univ parts) (mem : ∀ B, B ∈ parts ↔ (F.block s).part B)
    (key : G → I) (pick : I → G) (rep : Function.RightInverse pick key)
    (sel : ∀ g ∈ s, pick (key g) = g)
    (same : ∀ a, T.code {a} = index (F.pos s a))
    (tags : ∀ a, S.supp (T.code {a}) = (F.support (F.pos s a)).image key) :
    Presentation n (F.block s) (installed hn F index ∘ F.pos s) := by
  have e : installed hn F index ∘ F.pos s = T.cloned hn pick := by
    funext a
    dsimp only [Function.comp_apply,installed,View.cloned,View.edges]
    rw [← same]
    apply Clone.realization _ key pick rep
    · exact fun g hg => sel g (((F.mem s _).mp (mem_map.mpr ⟨a,mem_univ _,rfl⟩)) hg)
    · intro i
      exact (S.tag_mem_edge hn i _).trans (by rw [tags,mem_image])
  rw [e]
  exact T.cloned_presentation key hn pick (F.adm s) mem rep

end
end VCSimpler.FO.FacePool
