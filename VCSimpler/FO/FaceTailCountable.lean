module

public import VCSimpler.FO.FaceMultiplicity

/-! # Joint multiplicities at countable process ranks above ω -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal Ordinal

/-- Top terminal grade gives the successor internal rank. At a limit,
exhaustion also gives the same rank in both coordinates. Every infinite
carrier realizes the resulting countable-rank processes. -/
theorem joint_countable (V : Type) [Infinite V] {θ η : Ordinal.{0}}
    (high : ω < θ) (small : θ < ω₁)
    (pair : η = θ + 1 ∨ (η = θ ∧ Order.IsSuccLimit θ)) :
    #(jointOn V θ η) = ℵ₀ := by
  have same : jointOn V θ η = jointOn ℕ θ η := by
    rw [jointOn,jointOn,countable_rank_eq_on V small,countable_rank_eq_on ℕ small]
  rw [same]
  let α := θ - (ω + 1)
  have sm : α < ω₁ := (Ordinal.sub_le_self _ _).trans_lt small
  have eq : ω + 1 + α = θ := Ordinal.add_sub_cancel_of_le (Order.add_one_le_iff.mpr high)
  rcases pair with rfl | ⟨rfl,lim⟩
  · obtain ⟨M,t,_⟩ := (terminal_grade_iff sm ⊤ 0).mpr (.inr (by simp))
    have c := count_joint_on M.satisfies t.infinite
    rwa [t.ranks_top.1,t.ranks_top.2,eq] at c
  · have l : Order.IsSuccLimit α := isSuccLimit_sub lim.isSuccPrelimit (lim.add_one_lt high)
    obtain ⟨M,t,_⟩ := (terminal_grade_iff sm 0 0).mpr (.inl l.bot_lt)
    obtain ⟨r,i⟩ := t.ranks_zero_limit l
    have c := count_joint_on M.satisfies t.infinite
    rwa [r,i,eq] at c

end VCSimpler.FO.TriangleGraph.Wide
