module

public import VCSimpler.FO.GraphLimitCountsBase
public import VCSimpler.FO.GraphLimitAgreement

/-! # Counts of graph segments at every nonzero limit

At every limit above ω within range, the high segments are
parametrized by the possible unused counts.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal Cardinal
open scoped ENat

variable {δ : Ordinal.{0}}

/-- No high segment exists beyond the cardinal bound. -/
theorem highSegmentsAt_empty (big : 𝔠 < δ.card) : highSegmentsAt δ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨U,A,sat,high,rfl⟩
  exact big.not_ge ((Ordinal.card_le_card high).trans ((rank_cards_le sat).1.trans
    (min_le_right _ _)))

/-- Above ω in the possible rank range there is one high segment for
each unused count. -/
noncomputable def highSegmentsAtEquiv (lim : Order.IsSuccLimit δ) (gt : ω < δ)
    (fit : δ.card ≤ 𝔠) : ℕ∞ ≃ highSegmentsAt δ := by
  let Y := (𝔠 : Cardinal.{0}).ord.ToType
  have room : δ.card ≤ min #Y 𝔠 := le_min (fit.trans_eq (mk_ord_toType _).symm) fit
  choose A sat high unused _ using fun k : ℕ∞ =>
    graph_above_cut Y gt.le room k (β := δ) room
  let f (k : ℕ∞) : highSegmentsAt δ := ⟨_,Y,A k,sat k,high k,rfl⟩
  have large := add_omega_le_of_lt_limit lim gt
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro m n eq
    have same := (highSegmentAt_eq_iff lim large (sat m) (sat n) (high m) (high n)).mp
      (congrArg Subtype.val eq)
    exact (unused m).symm.trans (same.trans (unused n))
  · rintro ⟨_,W,H,s,h,rfl⟩
    exact ⟨Auxiliary.unusedCount H,Subtype.ext
      ((highSegmentAt_eq_iff lim large (sat _) s (high _) h).mpr (unused _))⟩

theorem highSegmentsAt_count (lim : Order.IsSuccLimit δ) (gt : ω < δ) (fit : δ.card ≤ 𝔠) :
    #(highSegmentsAt δ) = ℵ₀ := by
  let e := highSegmentsAtEquiv lim gt fit
  let _ := Countable.of_equiv ℕ∞ e
  let _ : Infinite (highSegmentsAt δ) := Infinite.of_injective (fun n : ℕ => e n)
    (fun _ _ eq => ENat.natCast_inj.mp (e.injective eq))
  exact mk_eq_aleph0 _

theorem highSegmentsAt_countable (lim : Order.IsSuccLimit δ) (gt : ω < δ) :
    (highSegmentsAt δ).Countable := by
  rcases le_or_gt δ.card 𝔠 with fit | big
  · exact (mk_le_aleph0_iff.mp (highSegmentsAt_count lim gt fit).le)
  rw [highSegmentsAt_empty big]
  exact Set.countable_empty

private theorem add_high (lim : Order.IsSuccLimit δ) (gt : ω < δ) {S : Set (SegmentAt δ)}
    (sub : S ⊆ graphSegmentsAt δ) {κ : Cardinal.{1}} (inf : ℵ₀ ≤ κ)
    (low : Cardinal.mk ↥(S ∩ lowSegmentsAt δ) = κ) : #S = κ := by
  have cover : S ⊆ (S ∩ lowSegmentsAt δ) ∪ highSegmentsAt δ := by
    rw [graphSegmentsAt_eq] at sub
    exact fun _ h => (sub h).imp_left fun l => ⟨h,l⟩
  refine le_antisymm ((mk_le_mk_of_subset cover).trans ((mk_union_le _ _).trans ?_))
    (low.ge.trans (mk_le_mk_of_subset Set.inter_subset_left))
  exact Cardinal.add_le_of_le inf low.le
    ((le_aleph0_iff_set_countable.mpr (highSegmentsAt_countable lim gt)).trans inf)

private theorem lift_inf {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ) : ℵ₀ ≤ Cardinal.lift.{1} κ := by
  rw [← Cardinal.lift_aleph0.{1,0},Cardinal.lift_le]
  exact h

/-- All realized graph segments above the first limit. -/
theorem graphSegmentsAt_count (lim : Order.IsSuccLimit δ) (gt : ω < δ) :
    #(graphSegmentsAt δ) = min (Cardinal.lift.{1} δ.card) (Order.succ 𝔠) := by
  apply add_high lim gt Set.Subset.rfl (le_min (lift_inf (aleph0_le_card.mpr gt.le))
    (aleph0_le_continuum.trans (Order.le_succ _)))
  rw [graphSegmentsAt_eq,Set.union_inter_cancel_left]
  exact lowSegmentsAt_count lim gt

/-- On an infinite carrier the cap on ranks is the smaller of its size
and the continuum. -/
theorem segmentsAtOn_count (V : Type) [Infinite V] (lim : Order.IsSuccLimit δ) (gt : ω < δ) :
    #(segmentsAtOn V δ) =
      min (Cardinal.lift.{1} δ.card) (Cardinal.lift.{1} (Order.succ (min #V 𝔠))) :=
  add_high lim gt (segmentsAtOn_subset V δ)
    (le_min (lift_inf (aleph0_le_card.mpr gt.le))
      (lift_inf ((le_min (aleph0_le_mk V) aleph0_le_continuum).trans (Order.le_succ _))))
    (lowSegmentsAtOn_count V lim gt)

end VCSimpler.FO.TriangleGraph.Wide
