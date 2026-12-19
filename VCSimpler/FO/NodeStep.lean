module

public import VCSimpler.FO.AuxiliaryPathStep
import VCSimpler.FO.AuxiliaryPreimages

/-! # A child carrying one prescribed edge to another -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset UnsignedCode

variable {M : Type} [lang.Structure M] [DecidableEq M]

/-- A single edge presents the same one-point block at every positive level. -/
private theorem singleton_block (L : Laws M) {n : ℕ} [NeZero n] {A : Finset M}
    (a : A ∈ edgesOn L.toLocalLaws n A) :
    ∃ D : PathStep.Block L n (baseData 1), D.edge 0 = A ∧
      LightSet (n-1) (↑(univ.biUnion D.edge) : Set M) := by
  have card := edge_width _ a
  obtain ⟨_, f, hf, eq⟩ := (mem_edgesOn _).mp a
  have listed := PathStep.listed L hf
  have pos : 0 < A.card := by
    rw [card]
    exact Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)
  let s : Fin 1 → Finset M := fun _ => A
  have union : univ.biUnion s = A := by
    ext x
    simp [s]
  have valid : DisjointBlock.Presentation n (baseData 1) s := by
    refine ⟨NeZero.pos n, admissible_singleton, fun _ _ _ => Subsingleton.elim _ _,
      fun _ => card, ?_, ?_⟩
    · intro C
      refine ⟨fun _ i sub => ?_, fun _ => trivial⟩
      obtain ⟨x, hx⟩ := card_pos.mp pos
      obtain ⟨j, hj, _⟩ := mem_biUnion.mp (sub hx)
      exact Subsingleton.elim j i ▸ hj
    · intro C _
      rcases C.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      have e : C = {i} := by ext j; rw [Subsingleton.elim j i]; simp [hi]
      rw [e, singleton_biUnion, card_singleton, Nat.add_sub_cancel, Nat.factorial_succ]
      change A.card = (n + 1) * n.factorial - n.factorial
      rw [card, Nat.add_mul, one_mul, Nat.add_sub_cancel]
      rfl
  have read (g : Family n (width n) M) (hg : ∀ i, univ.image (g i) = A) (u v : M) :
      Row n g u v ↔ u = L.order.value 1 ∧ v = L.order.value 1 := by
    apply Preimages.diagonal_row L.toLocalLaws listed
    intro i
    rw [← range_image, ← range_image, hg, eq]
  refine ⟨⟨s, valid, ?_, ?_⟩, rfl, ?_⟩
  · intro g sub
    rw [union] at sub
    constructor
    · intro h
      have m : univ.image g ∈ edgesOn L.toLocalLaws n A :=
        (mem_edgesOn _).mpr ⟨sub, g, h, rfl⟩
      exact ⟨0, eq_of_subset_of_card_le sub (by rw [card, edge_width _ m])⟩
    · rintro ⟨i, hi⟩
      exact (read (fun _ => g) (fun _ => hi) _ _).mpr ⟨rfl, rfl⟩
  · intro b g hg u v
    obtain rfl : b = fun _ => 0 := Subsingleton.elim _ _
    exact (read g hg u v).trans (diagonal (baseData 1) L.order.value (n := n) 0 u v).symm
  · change LightSet (n-1) (↑(univ.biUnion s) : Set M)
    rw [union, ← eq, range_image]
    apply (L.weights.light_range_iff L.order listed.2.2 listed.2.1).mpr
    intro i j ne
    exact (L.typing n _ _ _ hf).light _ (L.order.threshold_value 0) 0 i 0 j (listed.2.2.ne ne)

/-- Over any prescribed parent, a child can send a given edge to any
given edge at the next level. -/
theorem node_step (L : Laws M) (n : ℕ) [NeZero n] {x : M} (h : Node (n-1) x)
    {A B : Finset M} (a : A ∈ edgesOn L.toLocalLaws n A)
    (b : B ∈ edgesOn L.toLocalLaws (n+1) B) :
    ∃ z, Parent (n-1) z x ∧ Moves n z A B := by
  obtain ⟨D, rfl, _⟩ := singleton_block L a
  obtain ⟨E, rfl, light⟩ := singleton_block L b
  obtain ⟨z, par, _, move, _⟩ := PathStep.install D E h ∅ light
  exact ⟨z, par, move 0⟩

end VCSimpler.FO.Auxiliary.Survival
