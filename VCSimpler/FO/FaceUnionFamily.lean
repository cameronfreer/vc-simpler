module

public import VCSimpler.FO.FaceUnionSystem
public import VCSimpler.FO.FaceBoundaryFamily

/-! # A supported family from coherent completed patches -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset UnsignedCode
noncomputable section

variable {X G J : Type} [DecidableEq X] [DecidableEq G] [LinearOrder J]

/-- Completion gives admissibility in the chosen point enumeration of the patch. -/
theorem Patch.enum_admissible (p : Patch X J) : Admissible (enumerate p.T.data p.f) := by
  obtain ⟨m,e,eq,adm⟩ := p.done.admitted
  have sub : univ.map p.f ⊆ univ.map e := by rw [p.points,eq]
  obtain ⟨g,hg⟩ := Atlas.factor sub
  have closed : (enumerate p.T.data e).part (univ.map g) := by
    change p.T.data.part ((univ.map g).map e)
    rw [map_map,hg,p.points]
    exact p.whole
  have table : enumerate p.T.data p.f = (enumerate p.T.data e).pullback g := by
    rw [← hg]
    simp only [enumerate,Data.pullback,map_map]
    rfl
  rw [table]
  exact adm.of_embedding (Embedding.pullback _ g closed)

variable (F : Finset G → Patch (Finset G × ℕ) J) (round : G → J)
  (good : ∀ s, Good round s (F s))
  (sub : ∀ s t, s ⊆ t → Below s (F s) (F t))

/-- Coordinates occurring in the patch on their own support. -/
abbrev AssembledPoint := FamilyPoint (n := fun s => (F s).n) (fun s => (F s).f)

include good sub in
theorem assembled_home (s : Finset G) (x : Finset G × ℕ) (hx : x ∈ univ.map (F s).f) :
    x.1 ⊆ s ∧ x ∈ univ.map (F x.1).f := by
  rw [(F s).points] at hx
  have hs := (good s).points x hx
  refine ⟨hs,?_⟩
  rw [(F x.1).points]
  exact (sub x.1 s hs).points x hx (Subset.refl _)

/-- Assemble the given enumerations with no change to their finite tables. -/
def assembled : FaceFamily G (AssembledPoint F) :=
  family (n := fun s => (F s).n) (fun s => (F s).f)
    (fun s => enumerate (F s).T.data (F s).f) (fun s => (F s).enum_admissible)
    (fun s t h => (sub s t h).toSub.embedding) (assembled_home F round good sub)

@[simp] theorem assembled_size (s : Finset G) :
    (assembled F round good sub).size s = (F s).n := rfl

theorem assembled_padded (s : Finset G) :
    (assembled F round good sub).size s = faceSize s.card := (good s).size

@[simp] theorem assembled_block (s : Finset G) :
    (assembled F round good sub).block s = enumerate (F s).T.data (F s).f := rfl

@[simp] theorem assembled_pos_val (s : Finset G) (i : Fin (F s).n) :
    ((assembled F round good sub).pos s i).val = (F s).f i := rfl

@[simp] theorem assembled_support (x : AssembledPoint F) :
    (assembled F round good sub).support x = x.val.1 := rfl

theorem assembled_map_val (s : Finset G) (B : Finset (Fin (F s).n)) :
    (B.map ((assembled F round good sub).pos s)).map
      (⟨Subtype.val,Subtype.val_injective⟩ : AssembledPoint F ↪ Finset G × ℕ) =
      B.map (F s).f := by
  change (B.map (familyPos (n := fun t => (F t).n) (fun t => (F t).f)
    (assembled_home F round good sub) s)).map
      (⟨Subtype.val,Subtype.val_injective⟩ : AssembledPoint F ↪ Finset G × ℕ) =
      B.map (F s).f
  rw [map_map]
  rfl

end
end VCSimpler.FO.Unsigned.FaceBoundary
