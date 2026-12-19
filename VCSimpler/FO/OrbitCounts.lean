module

public import VCSimpler.FO.CountableRankFormula
public import VCSimpler.FO.InternalProcessCount

/-! # Multiplicities at countable ranks above ω

Vary the unused count at fixed height and terminal grade. The top grade
supplies every process rank and successor internal ranks above ω + 1.
At nonzero limit heights, grade zero supplies the limit internal ranks.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Ordinal Cardinal Auxiliary
open scoped ENat

variable {ξ α : Ordinal.{0}}

private theorem count_of_terminal {S : Set Process} (cnt : S.Countable)
    (small : α < ω₁) {k : ℕ∞} (allowed : 0 < α ∨ k ≠ 0)
    (mem : ∀ {M}, TerminalGrade M α k → graphProcess M.graph ∈ S) : #S = ℵ₀ := by
  choose M grade unused using fun n : ℕ => (terminal_grade_iff small k n).mpr allowed
  let f (n : ℕ) : S := ⟨_, mem (grade n)⟩
  have := cnt.to_subtype
  have : Infinite S := by
    apply Infinite.of_injective f
    intro i j eq
    obtain ⟨e⟩ := (NatModel.isoClass_eq _ _).mp
      ((process_eq_nat (M i) (M j)).mp (congrArg Subtype.val eq))
    exact ENat.natCast_inj.mp ((unused i).symm.trans
      ((unusedCount_eq e (M i).satisfies (M j).satisfies).trans (unused j)))
  exact mk_eq_aleph0 _

private theorem countable_tail (high : ω < ξ) (small : ξ < ω₁) :
    ∃ α < ω₁, ξ = ω + 1 + α :=
  ⟨ξ - (ω + 1), (Ordinal.sub_le_self _ _).trans_lt small,
    (Ordinal.add_sub_cancel_of_le (Order.add_one_le_iff.mpr high)).symm⟩

/-- Every countable process rank above ω has multiplicity ℵ₀. -/
theorem count_processes_above_omega (high : ω < ξ) (small : ξ < ω₁) :
    #(realizedProcesses {ξ}) = ℵ₀ := by
  have cnt : (realizedProcesses {ξ}).Countable := by
    apply (countable_processes_through ξ small).mono
    rintro _ ⟨V, G, sat, eq, rfl⟩
    exact ⟨V, G, sat, (Set.mem_singleton_iff.mp eq).le, rfl⟩
  obtain ⟨α, sm, rfl⟩ := countable_tail high small
  apply count_of_terminal cnt sm (k := ⊤) (.inr (by simp))
  exact fun {M} h => ⟨ℕ, M.graph, M.satisfies, h.ranks_top.1, rfl⟩

/-- Every countable internal rank above ω has multiplicity ℵ₀. -/
theorem count_internal_above_omega
    (high : ω < ξ) (small : ξ < ω₁) : #(internalProcesses ξ) = ℵ₀ := by
  have cnt := countable_internalProcesses ξ small
  obtain ⟨α, sm, rfl⟩ := countable_tail high small
  rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | lim
  · rw [add_zero]
    exact count_internal_omega_add_one
  · rw [Order.succ_eq_add_one, ← add_assoc] at cnt ⊢
    apply count_of_terminal cnt ((Order.lt_succ β).trans sm) (k := ⊤) (.inr (by simp))
    exact fun {M} h => (mem_internalProcesses_iff M.graph M.satisfies).mpr h.ranks_top.2
  · apply count_of_terminal cnt sm (k := 0) (.inl lim.bot_lt)
    exact fun {M} h => (mem_internalProcesses_iff M.graph M.satisfies).mpr (h.ranks_zero_limit lim).2

end VCSimpler.FO.TriangleGraph.Wide
