module

public import VCSimpler.FO.FaceMultiplicity

/-! # Joint and individual multiplicities at uncountable limits

Every uncountable ordinal absorbs the initial rank shift. At a limit
the exhausted system has equal process and internal ranks. The joint
count on one carrier then gives sharp counts on that carrier and globally.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal Ordinal
open scoped Classical

variable {V : Type} {θ r s : Ordinal.{0}}

private theorem count_between {S T U : Set Process} (lo : #S = ℵ₀) (hi : #U ≤ ℵ₀)
    (st : S ⊆ T) (tu : T ⊆ U) : #T = ℵ₀ :=
  le_antisymm ((mk_le_mk_of_subset tu).trans hi) (lo.ge.trans (mk_le_mk_of_subset st))

/-- The joint count for an exhausted extension gives both individual counts
on the same carrier at any uncountable limit, including ω₁. -/
theorem counts_on_of_uncountable_limit (high : ω₁ ≤ θ) (lim : Order.IsSuccLimit θ)
    (joint : let r := ω + 1 + θ
      #(jointOn V r (if Order.IsSuccLimit θ then r else r + 1)) = ℵ₀) :
    #(jointOn V θ θ) = ℵ₀ ∧ #(atRankOn V θ) = ℵ₀ ∧ #(atInternalOn V θ) = ℵ₀ := by
  have absorb : ω + 1 + θ = θ := (isPrincipal_add_omega 1).add_eq_right_of_le
    ((Cardinal.isSuccLimit_omega 1).add_one_lt omega0_lt_omega_one) high
  simp only [ite_eq_left lim,absorb] at joint
  exact ⟨joint,
    count_between joint (count_processes_le θ) Set.inter_subset_left Set.inter_subset_right,
    count_between joint (count_internal_le θ) (fun _ h => ⟨h.1.1,h.2⟩) Set.inter_subset_right⟩

/-- A countably infinite joint fibre on one carrier gives sharp joint
and individual multiplicities across all carriers, for any rank pair. -/
theorem counts_of_jointOn (joint : #(jointOn V r s) = ℵ₀) :
    Cardinal.mk ↥(realizedProcesses {r} ∩ internalProcesses s) = ℵ₀ ∧
      #(realizedProcesses {r}) = ℵ₀ ∧ #(internalProcesses s) = ℵ₀ := by
  have both : Cardinal.mk ↥(realizedProcesses {r} ∩ internalProcesses s) = ℵ₀ :=
    count_between joint (count_processes_le r) (fun _ h => ⟨h.1.2,h.2⟩) Set.inter_subset_left
  exact ⟨both,
    le_antisymm (count_processes_le r) (both.ge.trans (mk_le_mk_of_subset Set.inter_subset_left)),
    le_antisymm (count_internal_le s) (both.ge.trans (mk_le_mk_of_subset Set.inter_subset_right))⟩

end VCSimpler.FO.TriangleGraph.Wide
