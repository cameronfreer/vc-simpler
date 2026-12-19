module

public import VCSimpler.FO.FaceUnionSmall
public import VCSimpler.FO.FaceUnionRecursion
public import VCSimpler.FO.FaceUnionInherit
public import VCSimpler.FO.FaceUnionGrow

/-! # Coherent finite faces over an arbitrary set of generators -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n m : ℕ}
variable {G : Type} [DecidableEq G]
  {s t : Finset G} {p q : Patch (Finset G × ℕ) J}

variable {F : Finset G → Patch (Finset G × ℕ) J} {round : G → J}

/-- The boundary construction needs only the strict subfaces. -/
theorem extend_faces (good : ∀ t ⊂ s, Good round t (F t))
    (sub : ∀ u ⊂ s, ∀ t ⊆ u, Below t (F t) (F u)) :
    ∃ p, Good round s p ∧ (∀ t ⊂ s, Below t (F t) p) ∧ Older s p F := by
  rcases le_or_gt s.card 1 with small | large
  · exact small_step good sub small
  obtain ⟨a⟩ := paste_proper good sub
  obtain ⟨p,h,tr⟩ := grow_boundary good large a
  obtain ⟨ok,below⟩ := h.inherit_all good sub large
  exact ⟨p,ok,below,tr⟩

/-- There is no bound on the number of generators, the number of
rounds or the multiplicities of the assigned rounds. -/
theorem exists_patches (round : G → J) :
    ∃ F : Finset G → Patch (Finset G × ℕ) J, (∀ s, Good round s (F s)) ∧
      (∀ s t, s ⊆ t → Below s (F s) (F t)) ∧ ∀ s, Older s (F s) F := by
  let _ : Nonempty (Patch (Finset G × ℕ) J) := ⟨emptyPatch _ _⟩
  refine face_recursion_extra (Good round) (fun s p _ q => Below s p q)
    Older ?_ (fun _ _ good sub => extend_faces good sub) ?_
  · intro s p A B eq
    unfold Older
    refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => exists_congr fun t => ?_
    exact and_congr_right fun h => by rw [eq t h]
  · intro _ p _
    exact ⟨Patch.Sub.refl p,fun _ h _ => h,fun _ h _ => h⟩

end
end VCSimpler.FO.Unsigned.FaceBoundary
