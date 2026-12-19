module

public import VCSimpler.FO.FaceRouteData
public import VCSimpler.FO.FacePathLink

/-! # Moving the visible edges of the seed along the embedded path -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {G X M : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)]
  [lang.Structure M] [DecidableEq M]
  (f : Base G ↪[lang] M) (h : L.Placed)

include h

/-- The embedding preserves the prescribed transfer. Its output consists of
vertices, so it cannot be the repeated node that records an undefined map. -/
theorem carried_moves {n : ℕ} [NeZero n] {x : X} (vis : L.Visible n x) :
    Moves n (route f n) (carried f L n x) (carried f L (n+1) x) := by
  have link : L.Link n (L.supportAt n x) (L.supportAt (n+1) x) := ⟨x, vis, rfl, rfl⟩
  obtain ⟨a, ha⟩ := link.source.listing
  obtain ⟨b, hb⟩ := link.target.listing
  let u := put G n ∘ a
  let v := put G (n+1) ∘ b
  have tr : Auxiliary.transfer n (Base.path n) u v := by
    refine (h.tr n _ _ _).mpr ⟨a, b, rfl, rfl, rfl, ?_⟩
    rwa [ha, hb]
  refine ⟨atVertex f n ∘ a, atVertex f (n+1) ∘ b, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (MapClause.realize_atom n f (Base.path n) u v).mp
      ((f.map_rel (transferSymbol n) (transferPack n (Base.path n) u v)).mpr tr)
  · intro eq
    let i := Preimages.start (n+1)
    have bad : put G (n+1) (b i) = Base.path n := f.toEmbedding.injective (congrFun eq i)
    cases bad
  · rw [carried, ← ha, map_eq_image, image_image]
  · rw [carried, ← hb, map_eq_image, image_image]

variable (l : Laws M)
include l

/-- Pull back the finite initial segment of an eventually visible point.
The resulting run agrees with its prescribed edges throughout the tail. -/
theorem carried_run (x : X) :
    ∃ r : Auxiliary.Survival.Run (route f), ∃ N, ∀ i ≥ N, r.edge i = carried f L (i+1) x := by
  obtain ⟨N, vis⟩ := L.eventually_visible x
  have tail : Follows (route f) (fun i => carried f L (i+1) x) N :=
    fun i hi => carried_moves f h (vis (i+1) (Nat.le_succ_of_le hi))
  obtain ⟨b, follows, eq⟩ := tail.from_one l (Preimages.onto l) (marked_route f h)
  exact ⟨⟨b, follows⟩, N, eq⟩

end
end VCSimpler.FO.FacePool.Levels
