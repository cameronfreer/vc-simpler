module

public import VCSimpler.FO.FaceFamilyLabels
public import VCSimpler.FO.FaceLevels

/-! # Sizes and finite visibility in the sequence of representations -/

@[expose] public section

namespace VCSimpler.FO

open Finset Cardinal Unsigned FacePool
open scoped Classical

variable {G X : Type}

/-- A support and a position in that finite face specify a point. -/
theorem Unsigned.FaceFamily.card_le (F : FaceFamily G X) [Infinite G] :
    #X ≤ #G := by
  let loc (x : X) := (FaceFamily.Labels.home F x).choose
  let index (x : X) := (F.support x, (loc x).val)
  have recov (x) : F.pos (F.support x) (loc x) = x := (FaceFamily.Labels.home F x).choose_spec
  have inj : Function.Injective index := by
    intro x y eq
    have aux (s : Finset G) (i : Fin (F.size s)) (t : Finset G) (j : Fin (F.size t))
        (h : (s,i.val) = (t,j.val)) : F.pos s i = F.pos t j := by
      obtain ⟨rfl,a⟩ := Prod.mk.inj h
      rw [Fin.ext a]
    exact (recov x).symm.trans ((aux _ (loc x) _ (loc y) eq).trans (recov y))
  have h := mk_le_of_injective inj
  rwa [mk_prod,lift_id,lift_id,mk_finset_of_infinite,mk_nat,mk_mul_aleph0_eq] at h

theorem Unsigned.FaceFamily.card_eq (F : FaceFamily G X) [Infinite G] (gen : G ↪ X) :
    #X = #G := le_antisymm F.card_le (mk_le_of_injective gen.injective)

theorem FacePool.generator_card {α : Ordinal.{0}} (large : ℵ₀ ≤ α.card) :
    #(α.ToType × ℕ) = α.card := by
  rw [mk_prod,lift_id,lift_id,mk_toType,mk_nat]
  exact Cardinal.mul_eq_left large large aleph0_ne_zero

theorem FacePool.vertex_card [Infinite G] (n : ℕ) : #(Slot n ⊕ G) = #G := by
  rw [mk_sum,lift_id,lift_id]
  exact Cardinal.add_eq_right (aleph0_le_mk G) (mk_le_aleph0.trans (aleph0_le_mk G))

namespace FacePool.Levels

open Prefix Auxiliary.DisjointBlock
variable [DecidableEq G] {F : FaceFamily G X} {e : G ↪ (ℕ → Fin 2)} (L : Levels F e)

/-- At every sufficiently late level a common transversal contains all
points of the given finite set, with their whole face represented. -/
theorem finite_visible (A : Finset X) :
    ∃ N, ∀ n ≥ N, ∃ hn : L.cost 0 ≤ n, ∃ s, Transversal L.cost e n s ∧
      A ⊆ univ.map (F.pos s) ∧ Presentation n (F.block s) (L.edges n hn ∘ F.pos s) := by
  obtain ⟨N,h⟩ := eventually_transversal L.cost e (A.biUnion F.support)
  refine ⟨max (L.cost 0) N,fun n le => ?_⟩
  obtain ⟨hn,ge⟩ := max_le_iff.mp le
  obtain ⟨s,sub,tr⟩ := (h n ge).2
  refine ⟨hn,s,tr,?_,(L.atLevel n hn).present _ tr⟩
  intro x hx
  exact (F.mem s x).mpr ((subset_biUnion_of_mem _ hx).trans sub)

end FacePool.Levels
end VCSimpler.FO
