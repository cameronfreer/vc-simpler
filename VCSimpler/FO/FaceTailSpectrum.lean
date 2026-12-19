module

public import VCSimpler.FO.FaceTailModel
public import VCSimpler.FO.FaceTailOmega
public import VCSimpler.FO.FaceTailCountable
public import VCSimpler.FO.FaceTailMarginal

/-! # Complete distribution of the two Scott ranks for the graph theory -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open Cardinal Ordinal
open scoped Classical

/-- On a carrier of size κ take the cap to be min(κ, 𝔠). For the global
count take the cap to be 𝔠. The pair (ω, ω) singles out the prime model. -/
noncomputable def jointMultiplicity (cap : Cardinal.{0}) (r s : Ordinal.{0}) : Cardinal.{1} :=
  if ω ≤ r ∧ r.card ≤ cap ∧ (s = r + 1 ∨ (s = r ∧ Order.IsSuccLimit r)) then
    if r = ω ∧ s = ω then 1 else ℵ₀
  else 0

/-- Exact number of processes at any rank pair on one infinite vertex set. -/
theorem joint_counts_on (V : Type) [Infinite V] (r s : Ordinal.{0}) :
    #(jointOn V r s) = jointMultiplicity (min #V 𝔠) r s := by
  unfold jointMultiplicity
  split
  next valid =>
    obtain ⟨high,fit,pair⟩ := valid
    rcases high.eq_or_lt with rfl | gt
    · rcases pair with rfl | ⟨rfl,_⟩
      · rw [ite_eq_right (fun h => (Order.lt_succ (ω : Ordinal.{0})).ne h.2.symm)]
        exact (joint_omega V).2
      · rw [ite_eq_left ⟨rfl,rfl⟩]
        exact (joint_omega V).1
    rw [ite_eq_right (fun h => gt.ne' h.1)]
    rcases lt_or_ge r ω₁ with small | large
    · exact joint_countable V gt small pair
    rcases pair with rfl | ⟨rfl,lim⟩
    · exact joint_succ V r large fit
    · exact (counts_at_uncountable_limit V large lim (fit.trans (min_le_right _ _))
        (fit.trans (min_le_left _ _))).1
  next invalid =>
    apply Cardinal.mk_eq_zero_iff.mpr
    exact ⟨fun p => invalid (joint_restriction ⟨p.val,p.property⟩)⟩

/-- Exact number at any rank pair, counting a process only once across
all carriers on which it is realized. -/
theorem joint_counts (r s : Ordinal.{0}) :
    Cardinal.mk ↥(realizedProcesses {r} ∩ internalProcesses s) = jointMultiplicity 𝔠 r s := by
  let V := (𝔠 : Cardinal.{0}).out
  have size : #V = 𝔠 := Cardinal.mk_out _
  let _ : Infinite V := aleph0_le_mk_iff.mp (aleph0_le_continuum.trans size.ge)
  have onV := joint_counts_on V r s
  rw [size,min_self] at onV
  rcases lt_or_ge r ω₁ with small | high
  · rwa [jointOn,countable_rank_eq_on V small] at onV
  unfold jointMultiplicity at onV ⊢
  split
  next valid =>
    rw [ite_eq_left valid,ite_eq_right (fun h => (omega0_lt_omega_one.trans_le high).ne' h.1)] at onV
    rw [ite_eq_right (fun h => (omega0_lt_omega_one.trans_le high).ne' h.1)]
    exact (counts_of_jointOn onV).1
  next invalid =>
    apply Cardinal.mk_eq_zero_iff.mpr
    refine ⟨?_⟩
    rintro ⟨_,⟨W,G,sat,eq,rfl⟩,i⟩
    have ne : (jointOn W r s).Nonempty := ⟨_,⟨⟨G,sat,rfl⟩,⟨W,G,sat,eq,rfl⟩⟩,i⟩
    obtain ⟨a,b,c⟩ := joint_restriction ne
    exact invalid ⟨a,b.trans (min_le_right _ _),c⟩

end VCSimpler.FO.TriangleGraph.Wide
