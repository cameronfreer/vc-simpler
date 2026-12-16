module

public import VCSimpler.ProcessLevels
public import VCSimpler.MaximalSpectrum

/-! # Multiplicity of realizations at each infinite rank -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Cardinal UncountableModel Reading Reading.Context

universe u

variable {X : Type} {δ : Ordinal.{0}}

/-- At every infinite rank there are countably infinitely many distinct
processes with the maximal number of realizations in size ℵ₁. At uncountable
ranks they already have that many rigid realizations. The same family
exhausts the processes at any limit strictly above ω. -/
theorem maximal_process_family (hX : #X = ℵ₁) (inf : ω ≤ δ) (small : δ < ω_ 2) :
    ∃ f : ℕ∞ → Model.{u},
      (∀ K, AtRank δ (f K)) ∧
      Function.Injective (fun K => processThrough δ (f K)) ∧
      (∀ K, #(IsoClasses (InScottClass (X := X) (f K))) = 2 ^ ℵ₁) ∧
      (first ≤ δ → ∀ K, #(IsoClasses (RigidInClass (X := X) (f K))) = 2 ^ ℵ₁) ∧
      (ω < δ → Order.IsSuccLimit δ → ∀ M : Model.{u}, AtRank δ M →
        ∃ K, processThrough δ M = processThrough δ (f K)) := by
  let w : Stage := ⟨δ,omega0_pos.trans_le inf,small⟩
  let s (K : ℕ∞) := Classical.choice (samples.{u} w K)
  have rank (K) : AtRank δ (s K).X :=
    (rank_at_infinite inf (s K).recv).mpr ((s K).grade.symm ▸ (s K).generic)
  refine ⟨fun K => (s K).X,rank,?_,?_,?_,?_⟩
  · intro i j eq
    exact ((s i).same (s j)).mp ((processThrough_eq_iff (rank i) (rank j)).mp eq)
  · exact fun K => maximal_generic_class hX w (s K).X (s K).recv (s K).generic
  · exact fun big K => maximal_rigid_generic hX w big (s K).X (s K).recv (s K).generic
  · intro big lim M h
    obtain ⟨l,r⟩ := reaches_of_limit_rank lim big M h
    let K := gradeBound δ l
    exact ⟨K,(processThrough_eq_iff h (rank K)).mpr
      (potential_of_exact_empty r.1 (s K).recv.1
        ((rank_at_infinite inf r).mp h) (s K).generic)⟩

/-- In particular every process at any uncountable limit rank has the
maximum possible number of rigid realizations of cardinality ℵ₁. -/
theorem maximal_rigid_at_uncountable_limit (hX : #X = ℵ₁) (big : first ≤ δ)
    (lim : Order.IsSuccLimit δ) (M : Model.{u}) (h : AtRank δ M) :
    #(IsoClasses (RigidInClass (X := X) M)) = 2 ^ ℵ₁ := by
  have small := Ordinal.lift_lt.mp (h.symm.trans_lt (process_lt_second M.base))
  have inf := omega0_lt_omega_one.trans_le big
  obtain ⟨_,r⟩ := reaches_of_limit_rank lim inf M h
  exact maximal_rigid_generic hX ⟨δ,lim.pos,small⟩ big M r
    ((rank_at_infinite inf.le r).mp h)

end VCSimpler.Scott
