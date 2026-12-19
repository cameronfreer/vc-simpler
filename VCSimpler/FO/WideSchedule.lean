module

public import VCSimpler.FO.WideBase

/-! # Cardinality and scheduling for wide triangle frames -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal

private theorem size_dot (Y : Type) [Infinite Y] : #(Dot (ℕ × Y)) = #Y := by
  simp only [Dot, mk_prod, lift_id, mk_nat, aleph0_mul_mk_eq]
  exact Cardinal.mul_eq_left (aleph0_le_mk Y) (mk_le_aleph0.trans (aleph0_le_mk Y))
    (mk_ne_zero Bool)

/-- Adding the centers to the pairs of tips preserves the target cardinality. -/
theorem size_vertex {X Y : Type} [Uncountable Y] (h : #X ≤ #Y) :
    #(Vertex X (ℕ × Y)) = #Y := by
  rw [Vertex, mk_sum, lift_id, lift_id, size_dot, Cardinal.add_eq_right (aleph0_le_mk Y) h]

/-- Level zero separates the two colors. Every positive level lists all
center and row requests, so each center also receives at least two indices. -/
theorem schedule {X Y : Type} [Uncountable Y] [Infinite X] (h : #X ≤ #Y) (c : Y → Bool) :
    ∃ (o : ℕ × Y → X) (r : ℕ × Y → Row (ℕ × Y)), Rich o ∧
      (∀ x s (m : ℕ), ∃ i, m < i.1 ∧ o i = x ∧ r i = s) ∧
      ∀ a b : Y, c a ≠ c b → o (0, a) ≠ o (0, b) := by
  have card : #(X × Row (ℕ × Y)) = #Y := by
    rw [Row, mk_prod, lift_id, lift_id, mk_prod, lift_id, mk_finset_of_infinite, size_dot,
      Cardinal.mul_eq_self (aleph0_le_mk Y), Cardinal.mul_eq_right (aleph0_le_mk Y) h (mk_ne_zero X)]
  obtain ⟨e⟩ := Cardinal.eq.mp card.symm
  obtain ⟨tag⟩ : Nonempty (Bool ↪ X) :=
    (Cardinal.le_def _ _).mp (mk_le_aleph0.trans (aleph0_le_mk X))
  let o : ℕ × Y → X
    | (0, y) => tag (c y)
    | (_ + 1, y) => (e y).1
  let r (i : ℕ × Y) := (e i.2).2
  refine ⟨o, r, ?_, ?_, fun _ _ ne => tag.injective.ne ne⟩
  · intro x
    obtain ⟨y, hy⟩ := e.surjective (x, ∅, ∅)
    have hx : (e y).1 = x := congrArg Prod.fst hy
    exact ⟨(1, y), (2, y), hx, hx, by simp⟩
  · intro x s m
    obtain ⟨y, hy⟩ := e.surjective (x, s)
    exact ⟨(m + 1, y), Nat.lt_succ_self m, congrArg Prod.fst hy, congrArg Prod.snd hy⟩

end VCSimpler.FO.TriangleGraph.Wide
