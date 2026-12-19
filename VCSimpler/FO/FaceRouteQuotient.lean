module

public import VCSimpler.FO.FaceRouteInside
public import VCSimpler.FO.FaceRouteMove

/-! # The survivors of an extension of the seed

Surjectivity of the selectors supplies earlier representatives of each
seed point. Any run that enters the seed then follows a single visible
point for the rest of the path.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {G X M : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)]
  [lang.Structure M] [DecidableEq M]
  (f : Base G ↪[lang] M) (h : L.Placed) (l : Laws M)

def representative (x : X) : Auxiliary.Survival.Run (route f) :=
  (carried_run f h l x).choose

theorem representative_tail (x : X) :
    ∃ N, ∀ i ≥ N, (representative f h l x).edge i = carried f L (i+1) x :=
  (carried_run f h l x).choose_spec

/-- The chosen runs distinguish all seed points, even if they use
different sets of vertices before reaching the seed. -/
def pointEmbedding : X ↪ Point l (route f) where
  toFun x := point l (representative f h l x)
  inj' := by
    intro x y eq
    obtain ⟨i,hi⟩ := (point_eq_iff l _ _).mp eq
    obtain ⟨j,hj⟩ := representative_tail f h l x
    obtain ⟨k,hk⟩ := representative_tail f h l y
    obtain ⟨a,ha⟩ := L.eventually_visible x
    obtain ⟨b,hb⟩ := L.eventually_visible y
    let m := max (max i j) (max k (max a b))
    apply carried_inj f (ha (m+1) (by unfold m; omega)) (hb (m+1) (by unfold m; omega))
    rw [← hj m (by unfold m; omega),← hk m (by unfold m; omega)]
    exact hi m (by unfold m; omega)

theorem point_of_hit (r : Auxiliary.Survival.Run (route f)) (i : ℕ)
    (inside : (r.edge i : Set M) ⊆ Set.range f) :
    ∃ x, pointEmbedding f h l x = point l r := by
  obtain ⟨x,vis,eq⟩ := old_edge f h l r i inside
  have tail : Follows (route f) (fun j => carried f L (j+1) x) i :=
    fun j le => carried_moves f h (L.persist vis (Nat.succ_le_succ le))
  obtain ⟨k,hk⟩ := representative_tail f h l x
  refine ⟨x,(point_eq_iff l _ _).mpr ⟨max i k,fun j ge => ?_⟩⟩
  rw [hk j (max_le_iff.mp ge).2]
  exact tail.agree l (r.follows.tail (Nat.zero_le _)) eq.symm (max_le_iff.mp ge).1

theorem pointEmbedding_onto
    (hit : ∀ r : Auxiliary.Survival.Run (route f), ∃ i, (r.edge i : Set M) ⊆ Set.range f) :
    Function.Surjective (pointEmbedding f h l) := by
  intro u
  obtain ⟨r,rfl⟩ := Quotient.exists_rep u
  obtain ⟨i,hi⟩ := hit r
  exact point_of_hit f h l r i hi

end
end VCSimpler.FO.FacePool.Levels
