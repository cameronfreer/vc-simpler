module

public import VCSimpler.SegmentFibres
public import VCSimpler.InternalCount

/-! # The unique extension of a high segment at internal rank ω₁ -/

@[expose] public section

namespace VCSimpler.Scott

open Ordinal Cardinal

universe u

/-- Internal Scott rank on potential-isomorphism classes. -/
noncomputable def AllProcesses.internalRank : AllProcesses.{u} → Ordinal.{u} :=
  Quotient.lift (fun x => Scott.internalRank x.val.carrier)
    (fun _ _ h => (ranks_of_potential h).2)

@[simp] theorem AllProcesses.internalRank_mk (M : Model.{u}) :
    AllProcesses.internalRank ⟦⟨M,trivial⟩⟧ = Scott.internalRank M.carrier := rfl

/-- Exactly one full process extending a high segment has internal rank ω₁. -/
theorem segment_minimum_count {p : Segments.{u}} (hp : p ∈ highSegments) :
    #{q : AllProcesses.{u} // truncate q = p ∧
      q.internalRank = Ordinal.lift.{u} (ω₁ : Ordinal.{0})} = 1 := by
  obtain ⟨r,hr,rfl⟩ := hp
  obtain ⟨s⟩ := examples.{u} 0
  let q : AllProcesses.{u} := ⟦⟨s.X,trivial⟩⟧
  refine @mk_eq_one _ ?_ ⟨q,truncate_eq_of_high s.rank.ge hr,s.rank_zero⟩
  constructor
  rintro ⟨a,_,ha⟩ ⟨b,_,hb⟩
  apply Subtype.ext
  change a = b
  revert ha hb
  refine Quotient.inductionOn₂ a b ?_
  intro x y hx hy
  exact Quotient.sound (internal_unique (X := x.val) (Y := y.val) hx hy)

end VCSimpler.Scott
