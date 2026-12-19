module

public import VCSimpler.FO.FaceHeight

/-! # The union of finite blocks indexed by finite sets of generators -/

@[expose] public section
namespace VCSimpler.FO.Unsigned

open Finset UnsignedCode System.LinearLabels
open scoped Classical

/-- The points have finite supports. Each inclusion of generator sets
is witnessed by a closed block embedding respecting the point coordinates.
Injectivity of the coordinates forces all composites to agree. -/
structure FaceFamily (G X : Type) where
  support : X → Finset G
  size : Finset G → ℕ
  pos : ∀ s, Fin (size s) ↪ X
  block : ∀ s, Data (Fin (size s))
  adm : ∀ s, Admissible (block s)
  mem : ∀ s x, x ∈ univ.map (pos s) ↔ support x ⊆ s
  inc : ∀ ⦃s t⦄, s ⊆ t → ∃ e : UnsignedCode.Embedding (block s) (block t),
    e.toEmbedding.trans (pos t) = pos s

namespace FaceFamily

variable {G X J : Type} (F : FaceFamily G X)

theorem inter [DecidableEq G] [DecidableEq X] (s t : Finset G) :
    univ.map (F.pos s) ∩ univ.map (F.pos t) = univ.map (F.pos (s ∩ t)) := by
  ext x
  rw [mem_inter,F.mem,F.mem,F.mem]
  exact ⟨fun h => subset_inter h.1 h.2,fun h => ⟨h.trans inter_subset_left,h.trans inter_subset_right⟩⟩

theorem cover (B : Finset X) : B ⊆ univ.map (F.pos (B.biUnion F.support)) := by
  intro x hx
  exact (F.mem _ x).mpr fun _ hu => mem_biUnion.mpr ⟨x,hx,hu⟩

/-- All enumerated subblocks of faces are charts. The union of two
finite generator sets provides the common comparison chart. -/
noncomputable def atlas : Atlas X := Atlas.ofDirected
  (fun {_} f p => ∃ s, ∃ e : UnsignedCode.Embedding p (F.block s),
    e.toEmbedding.trans (F.pos s) = f)
  (by
    rintro _ _ _ ⟨s,e,_⟩
    exact (F.adm s).of_embedding e)
  (by
    intro B
    let s := B.biUnion F.support
    exact ⟨_,F.pos s,F.block s,⟨s,UnsignedCode.Embedding.refl _ (F.adm s).laws.whole,rfl⟩,
      F.cover B⟩)
  (by
    rintro _ _ _ _ _ _ ⟨s,i,rfl⟩ ⟨t,j,rfl⟩
    obtain ⟨a,ha⟩ := F.inc (show s ⊆ s ∪ t from subset_union_left)
    obtain ⟨b,hb⟩ := F.inc (show t ⊆ s ∪ t from subset_union_right)
    exact ⟨_,F.pos (s ∪ t),_,i.trans a,j.trans b,
      congrArg (fun f => i.toEmbedding.trans f) ha,
      congrArg (fun f => j.toEmbedding.trans f) hb⟩)

theorem chart (s) : F.atlas.chart (F.pos s) (F.block s) :=
  ⟨s,UnsignedCode.Embedding.refl _ (F.adm s).laws.whole,rfl⟩

theorem legal [LinearOrder J] {l : X → Mark J}
    (lab : ∀ s, Labelled (F.block s) (l ∘ F.pos s)) {n} {f : Fin n ↪ X} {p}
    (ch : F.atlas.chart f p) : Labelled p (l ∘ f) := by
  obtain ⟨s,i,rfl⟩ := ch
  exact (lab s).restrict i

theorem all_marked {l : X → Mark J}
    (dep : ∀ s x, l (F.pos s x) ≠ none) (x : X) : l x ≠ none := by
  obtain ⟨y,_,hy⟩ := mem_map.mp ((F.mem (F.support x) x).mpr (Subset.refl _))
  exact fun h => dep _ y ((congrArg l hy).trans h)

end FaceFamily
end VCSimpler.FO.Unsigned
