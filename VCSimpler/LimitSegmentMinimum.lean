module

public import VCSimpler.LimitSegments
public import VCSimpler.SegmentMinimum

/-! # The minimum internal rank above a high limit segment

At every nonzero limit δ, membership in the high segment forces reception
at δ. This matters at ω, where models stopping at finite heights can also
have internal rank ω. Among the extensions reaching δ, exactly the exhausted
process has internal rank δ.
-/

@[expose] public section

namespace VCSimpler.Scott.LimitSegments

open TauCeti Reading Ordinal Cardinal

universe u

variable {δ : Ordinal.{0}} {p : LimitSegments.{u} δ}

/-- Every extension of a high segment has internal rank at least the cut. -/
theorem le_internalRank_of_high (lim : Order.IsSuccLimit δ) {q : AllProcesses.{u}}
    (h : truncate δ q ∈ high δ) : Ordinal.lift.{u} δ ≤ q.internalRank := by
  induction q using Quotient.inductionOn with
  | _ x =>
    obtain ⟨_,rec⟩ := (mem_high_iff lim x.val).mp h
    exact (reached_le_rank rec).trans selfStabilizationOrdinal_le_internalScottRank

/-- An extension attains the minimum precisely when it reaches δ with
no surviving points. -/
theorem minimum_iff_exhausted (lim : Order.IsSuccLimit δ) (hp : p ∈ high δ) (M : Model.{u}) :
    (⟦M⟧ : LimitSegments δ) = p ∧ AtInternal δ M ↔
      ∃ l : M.carrier → Stamp, Receiver δ l ∧ ∀ x, l x ≠ none := by
  constructor
  · rintro ⟨rfl,rank⟩
    obtain ⟨l,rec⟩ := (mem_high_iff lim M).mp hp
    exact ⟨l,rec,(internal_iff_no_top lim rec).mp rank⟩
  · rintro ⟨l,rec,free⟩
    obtain ⟨N,reach,rfl⟩ := hp
    exact ⟨Quotient.sound ((initial_iff lim M N).mpr (.inr ⟨⟨l,rec⟩,reach⟩)),
      (internal_iff_no_top lim rec).mpr free⟩

/-- Exactly one full process extending a high segment has internal rank δ. -/
theorem minimum_count (lim : Order.IsSuccLimit δ) (hp : p ∈ high δ) :
    #{q : AllProcesses.{u} // truncate δ q = p ∧ q.internalRank = Ordinal.lift.{u} δ} = 1 := by
  have small : δ < ω_ 2 := by
    obtain ⟨M,reach,_⟩ := hp
    exact lt_of_not_ge fun le => misses_second (reach.below le)
  obtain ⟨s⟩ := samples.{u} ⟨δ,lim.pos,small⟩ 0
  have rank : AtInternal δ s.X := (internal_iff_grade_zero lim s.recv).mpr s.grade
  have free := (internal_iff_no_top lim s.recv).mp rank
  let q : AllProcesses.{u} := ⟦⟨s.X,trivial⟩⟧
  refine @mk_eq_one _ ?_ ⟨q,(minimum_iff_exhausted lim hp s.X).mpr ⟨s.label,s.recv,free⟩⟩
  constructor
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  apply Subtype.ext
  change a = b
  revert ha hb
  refine Quotient.inductionOn₂ a b ?_
  intro x y hx hy
  obtain ⟨_,r,empty⟩ := (minimum_iff_exhausted lim hp x.val).mp hx
  obtain ⟨_,t,empty'⟩ := (minimum_iff_exhausted lim hp y.val).mp hy
  exact Quotient.sound (potential_of_exact_empty r.1 t.1
    (exact_above_determining r (empty_determines empty))
    (exact_above_determining t (empty_determines empty')))

end VCSimpler.Scott.LimitSegments
