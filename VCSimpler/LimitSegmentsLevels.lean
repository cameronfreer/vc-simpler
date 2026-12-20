module

public import VCSimpler.LimitSegments
public import VCSimpler.ProcessLevels

/-! # Limit segments as sequences of realized levels -/

@[expose] public section

namespace VCSimpler.Scott.LimitSegments

open Reading Ordinal Cardinal
open scoped Classical

universe u

variable {δ : Ordinal.{0}}

/-- The realized tuple types, in all arities, at every depth below δ. -/
def levels (δ : Ordinal.{0}) (M : Model.{u}) :=
  fun i : Set.Iio δ => level M i.val

theorem levels_eq_iff (δ : Ordinal.{0}) (M N : Model.{u}) :
    levels δ M = levels δ N ↔ (initial δ).r M N := by
  constructor
  · intro h β lt
    have eq : level M β = level N β := congrFun h ⟨β,lt⟩
    exact ⟨(level_subset_iff ..).mp fun n => (congrFun eq n).subset,
      (level_subset_iff ..).mp fun n => (congrFun eq n).symm.subset⟩
  · intro h
    funext i n
    obtain ⟨a,b⟩ := h i.val i.property
    exact Set.Subset.antisymm ((level_subset_iff ..).mpr a n) ((level_subset_iff ..).mpr b n)

/-- The segment quotient parametrizes exactly the sequences realized by models. -/
noncomputable def levelsEquiv (δ : Ordinal.{0}) :
    LimitSegments.{u} δ ≃ Set.range (levels.{u} δ) :=
  (Quotient.congrRight fun M N => (levels_eq_iff δ M N).symm).trans
    (Setoid.quotientKerEquivRange (levels δ))

@[simp] theorem levelsEquiv_mk (δ : Ordinal.{0}) (M : Model.{u}) :
    (levelsEquiv δ ⟦M⟧).val = levels δ M := rfl

theorem levels_count (lim : Order.IsSuccLimit δ) :
    #(Set.range (levels.{u} δ)) = min (Cardinal.lift.{u+1} δ.card) (ℵ_ 2) :=
  (mk_congr (levelsEquiv.{u} δ)).symm.trans (count lim)

theorem levels_fibre_count (lim : Order.IsSuccLimit δ) (M : Model.{u}) :
    #{q : AllProcesses.{u} // (levelsEquiv δ (truncate δ q)).val = levels δ M} =
      if Reaches M.carrier δ then ℵ_ 2 else 1 := by
  have eq (q : AllProcesses.{u}) :
      (levelsEquiv δ (truncate δ q)).val = levels δ M ↔ truncate δ q = ⟦M⟧ := by
    rw [← levelsEquiv_mk δ M,Subtype.val_inj,(levelsEquiv δ).injective.eq_iff]
  simp only [eq]
  exact fibre_count_mk lim M

/-- Above ω the distinguished segment is also detected by process rank.
At ω the rank test would include every model. -/
theorem mem_high_iff_rank (lim : Order.IsSuccLimit δ) (big : ω < δ) (M : Model.{u}) :
    (⟦M⟧ : LimitSegments δ) ∈ high δ ↔ Ordinal.lift.{u} δ ≤ processRank M.carrier := by
  rw [mem_high_iff lim]
  refine ⟨fun ⟨_,r⟩ => reached_le_rank r,fun ge => ?_⟩
  rcases ge.eq_or_lt with eq | gt
  · exact reaches_of_limit_rank lim big M eq.symm
  apply M.base.to_cut
  rintro ξ lt ⟨_,r⟩
  by_contra stop
  apply gt.not_ge
  refine ((process_le _).mpr (terminal_stable r stop)).trans (Ordinal.lift_le.mpr ?_)
  apply (Ordinal.add_le_iff omega0_ne_zero).mpr
  intro β hβ
  obtain ⟨n,rfl⟩ := lt_omega0.mp hβ
  exact lim.add_natCast_lt lt n

end VCSimpler.Scott.LimitSegments
