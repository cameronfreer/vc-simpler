module

public import VCSimpler.ForestRank

/-! # The first stationary round, including the two zero remainders -/

@[expose] public section

namespace VCSimpler.Reading

open Ordinal Order Chart Context

variable {M : Type} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

/-- The first round deleting no vertex is ω times the height plus
the finite last bound. An unbounded last bound contributes zero. -/
theorem first_stationary (r : Receiver ξ l) {t} (h : Records ξ l t) :
    IsLeast {α : Ordinal.{0} | ∀ x : M, Survives α x ↔ Survives (succ α) x}
      (ω * ξ + ↑(gradeBound ξ l).toNat) := by
  have move (α : Ordinal.{0}) (a : ∃ x : M, ErasedAt α x) :
      ¬ ∀ x : M, Survives α x ↔ Survives (succ α) x := by
    obtain ⟨x,s,n⟩ := a
    exact fun e => n ((e x).mp s)
  cases k : gradeBound ξ l using ENat.recTopCoe with
  | top =>
    rw [ENat.toNat_top,Nat.cast_zero,add_zero]
    have unb : Records ξ l (.inr ⊤) := (h.unbounded r k) ▸ h
    refine ⟨fun x => ⟨fun s => ?_,fun s => s.mono (le_succ _)⟩,
      fun α eq => le_of_not_gt fun lt => move α (erased_before r lt) eq⟩
    have na := (unbounded_rank r unb x).mpr ((survives_top r x).mp s)
    exact (survives_rank _ _).mpr fun a => (na a).elim
  | coe K =>
    rw [ENat.toNat_natCast]
    obtain ⟨wf,e⟩ := finite_bound_rank r k
    rw [← e]
    refine ⟨fun x => ⟨fun s => ?_,fun s => s.mono (le_succ _)⟩,?_⟩
    · exact (lt_irrefl _ ((below_root wf _).mpr ⟨x,s⟩)).elim
    intro α eq
    apply le_of_not_gt
    intro lt
    obtain ⟨x,s⟩ := (below_root wf α).mp lt
    obtain ⟨y,a,hy⟩ := (wf.apply x).mem_range_rank_of_le ((survives_rank _ _).mp s (wf.apply x))
    exact move α ⟨y,(erased_rank _ _).mpr ⟨a,hy⟩⟩ eq

/-- The quotient of the first stationary round by ω is the height. -/
theorem height_from_stopping_time (r : Receiver ξ l) {t} (h : Records ξ l t)
    {τ : Ordinal.{0}} (stops : IsLeast {α | ∀ x : M, Survives α x ↔ Survives (succ α) x} τ) :
    τ / ω = ξ := by
  rw [stops.unique (first_stationary r h)]
  apply Ordinal.div_eq le_self_add
  rw [mul_add_one]
  rw [add_lt_add_iff_left]
  exact natCast_lt_omega0 _

end VCSimpler.Reading
