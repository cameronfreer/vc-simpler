module

public import VCSimpler.RankSpectrum

/-! # Joint spectrum of the two Scott ranks

An internal rank determines the process rank. Thus each nonempty joint
class count is the count for the internal rank alone.
-/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Cardinal

universe u

/-- The supremum of tuple ranks is the predecessor of a successor internal
rank, and equals the internal rank when the latter is a limit. -/
theorem AtInternal.atRank_iff {X : Model.{u}} {r s : Ordinal.{0}} (h : AtInternal s X) :
    AtRank r X ↔ s = r + 1 ∨ (s = r ∧ Order.IsSuccLimit r) := by
  constructor
  · intro hr
    rcases zero_or_succ_or_isSuccLimit r with rfl | ⟨δ,rfl⟩ | lim
    · have low := (omega_le_process X).trans_eq hr
      rw [Ordinal.lift_zero] at low
      exact (omega0_pos.not_ge low).elim
    · rw [Order.succ_eq_add_one] at hr ⊢
      exact .inl (Ordinal.lift_inj.mp (h.symm.trans (internal_of_successor δ X hr)))
    rcases (process_iff_internal_limit lim X).mp hr with eq | eq
    · exact .inr ⟨Ordinal.lift_inj.mp (h.symm.trans eq),lim⟩
    · exact .inl (Ordinal.lift_inj.mp (h.symm.trans eq))
  rintro (rfl | ⟨rfl,lim⟩)
  · unfold AtInternal at h
    rw [Ordinal.lift_add_one] at h
    unfold AtRank
    apply le_antisymm
    · rw [processRank_def]
      exact Ordinal.iSup_le fun p => Order.lt_add_one_iff.mp
        ((orbitRank_lt_internalScottRank (L := chartLanguage) p.2).trans_le h.le)
    · rw [← Order.succ_le_succ_iff, Order.succ_eq_add_one, Order.succ_eq_add_one]
      exact h.ge.trans internalScottRank_le_succ_selfStabilizationOrdinal
  · exact (process_iff_internal_limit lim X).mpr (.inl h)

open Classical in
/-- Joint multiplicities up to potential isomorphism. Equal ranks strictly
above ω give a single process at a limit. All other realized pairs give
countably infinitely many processes, including the pair (ω, ω). -/
theorem joint_rank_spectrum (r s : Ordinal.{0}) :
    #(Classes (fun X : Model.{u} => AtRank r X ∧ AtInternal s X)) =
      if ω ≤ r ∧ r < ω_ 2 ∧ (s = r + 1 ∨ (s = r ∧ Order.IsSuccLimit r)) then
        if ω < r ∧ s = r then 1 else ℵ₀
      else 0 := by
  split
  · rename_i allowed
    obtain ⟨low,small,pair⟩ := allowed
    have forget : (fun X : Model.{u} => AtRank r X ∧ AtInternal s X) = AtInternal s := by
      funext X
      exact propext ⟨And.right,fun h => ⟨h.atRank_iff.mpr pair,h⟩⟩
    rw [forget,internal_rank_spectrum]
    rcases pair with rfl | ⟨rfl,lim⟩
    · have lo := low.trans (lt_add_one r).le
      have hi := (Cardinal.isSuccLimit_omega 2).add_one_lt small
      have nonlim : ¬ Order.IsSuccLimit (r + 1) := by
        rw [← Order.succ_eq_add_one]
        exact Order.not_isSuccLimit_succ _
      simp [lo,hi,nonlim,(lt_add_one r).ne']
    · simp [low,small,lim]
  · rename_i outside
    apply Cardinal.mk_eq_zero_iff.mpr
    refine ⟨fun q => outside ?_⟩
    obtain ⟨hr,hs⟩ := q.out.property
    exact ⟨Ordinal.lift_le.mp (by rw [lift_omega0,← hr]; exact omega_le_process _),
      Ordinal.lift_lt.mp (hr.symm.trans_lt (process_lt_second q.out.val.base)),
      hs.atRank_iff.mp hr⟩

end VCSimpler.Scott
