module

public import VCSimpler.FO.GraphLimitCountsSegments
public import VCSimpler.FO.MinimumCarrier

/-! # Full processes extending a graph segment at a limit

Keep the unused count fixed and realize the heights δ + β. The resulting
ranks distinguish as many extensions as the carrier bound permits.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal Cardinal

variable {δ : Ordinal.{0}} {p : SegmentAt δ} {W : Type} {H : SimpleGraph W}

/-- A segment of a high-rank model has only high-rank realizations. -/
theorem rank_ge_of_highSegmentAt (lim : Order.IsSuccLimit δ)
    (sat : letI := model H; W ⊨ Auxiliary.graphTheory)
    (hp : graphSegmentAt H δ ∈ highSegmentsAt δ) : δ ≤ processRank H := by
  obtain ⟨U,A,t,high,seg⟩ := hp
  exact le_of_not_gt fun lt => lt.not_ge (high.trans_eq (congrArg Sigma.fst
    (process_eq_of_segmentAt_low lim sat lt seg.symm).symm))

theorem extensionsAtOn_empty_of_small (V : Type) (lim : Order.IsSuccLimit δ)
    (hp : p ∈ highSegmentsAt δ) (small : #V < δ.card) : extensionsAtOn V p = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨A,sat,rfl,rfl⟩
  exact small.not_ge ((Ordinal.card_le_card (rank_ge_of_highSegmentAt lim sat hp)).trans
    ((rank_cards_le sat).1.trans (min_le_left _ _)))

/-- A high segment has the maximal number of extensions on each sufficiently large carrier. -/
theorem extensionsAtOn_count_of_high (V : Type) (lim : Order.IsSuccLimit δ)
    (sat : letI := model H; W ⊨ Auxiliary.graphTheory)
    (high : δ ≤ processRank H)
    (room : δ.card ≤ #V) :
    #(extensionsAtOn V (graphSegmentAt H δ)) =
      Cardinal.lift.{1} (Order.succ (min #V 𝔠)) := by
  have inf := omega0_le_of_isSuccLimit lim
  let _ : Infinite V := aleph0_le_mk_iff.mp ((aleph0_le_card.mpr inf).trans room)
  have fit : δ.card ≤ min #V 𝔠 := le_min room
    ((Ordinal.card_le_card high).trans ((rank_cards_le sat).1.trans (min_le_right _ _)))
  have sub : extensionsAtOn V (graphSegmentAt H δ) ⊆ realizedProcessesOn V := by
    rintro _ ⟨A,t,_,rfl⟩
    exact ⟨A,t,rfl⟩
  refine le_antisymm ((mk_le_mk_of_subset sub).trans (realizedProcessesOn_card_le V))
    (processes_ge_of_high_unused V inf fit (Auxiliary.unusedCount H) ?_)
  intro A β t _ h eq
  exact ⟨A,t,(graphSegmentAt_eq_iff_of_limit lim t sat).mpr (.inr (.inr ⟨h,high,eq⟩)),rfl⟩

/-- A carrier of size continuum suffices for the full global fibre. -/
theorem extensionsAt_count_of_high (lim : Order.IsSuccLimit δ)
    (sat : letI := model H; W ⊨ Auxiliary.graphTheory)
    (high : δ ≤ processRank H) :
    #(extensionsAt (graphSegmentAt H δ)) = Order.succ 𝔠 := by
  have sub : extensionsAt (graphSegmentAt H δ) ⊆ realizedProcesses Set.univ := by
    rintro _ ⟨V,A,t,_,rfl⟩
    exact ⟨V,A,t,Set.mem_univ _,rfl⟩
  let V := (𝔠 : Cardinal.{0}).ord.ToType
  have size : #V = 𝔠 := mk_ord_toType _
  have room := (Ordinal.card_le_card high).trans
    (((rank_cards_le sat).1.trans (min_le_right _ _)).trans_eq size.symm)
  have count := extensionsAtOn_count_of_high V lim sat high room
  rw [size,min_self,Cardinal.lift_succ,Cardinal.lift_continuum] at count
  exact le_antisymm ((mk_le_mk_of_subset sub).trans realizedProcesses_card_le)
    (count.ge.trans (mk_le_mk_of_subset (extensionsAtOn_subset V _)))

/-- A low segment determines the full process. A high segment has
as many extensions as there are processes altogether. -/
theorem extensionsAt_count_of_limit (lim : Order.IsSuccLimit δ)
    (sat : letI := model H; W ⊨ Auxiliary.graphTheory) :
    #(extensionsAt (graphSegmentAt H δ)) =
      if processRank H < δ then 1 else Order.succ 𝔠 := by
  split
  · rename_i low
    exact extensionsAt_count_of_low lim ⟨W,H,sat,low,rfl⟩
  rename_i high
  exact extensionsAt_count_of_high lim sat (le_of_not_gt high)

/-- For a low segment the unique extension first occurs on a carrier
of size the cardinality of its rank. -/
theorem extensionsAtOn_card_of_low (V : Type) (lim : Order.IsSuccLimit δ)
    (sat : letI := model H; W ⊨ Auxiliary.graphTheory) (low : processRank H < δ) :
    #(extensionsAtOn V (graphSegmentAt H δ)) = if (processRank H).card ≤ #V then 1 else 0 := by
  split
  · rename_i room
    obtain ⟨A,t,eq⟩ := (graphProcess_mem_on_iff sat V).mpr room
    exact extensionsAtOn_count_of_low lim ⟨W,H,sat,low,rfl⟩
      ⟨A,t,segmentAt_eq_of_process_eq δ t eq⟩
  rename_i miss
  apply Cardinal.mk_eq_zero_iff.mpr
  refine ⟨?_⟩
  rintro ⟨_,A,t,seg,rfl⟩
  exact miss ((graphProcess_mem_on_iff sat V).mp
    ⟨A,t,(process_eq_of_segmentAt_low lim sat low seg.symm).symm⟩)

/-- Exact fibre size on a fixed carrier, including the case of no
representative. At high rank, only the size of the cut matters for
existence. At low rank the size of the process rank matters. -/
theorem extensionsAtOn_count_of_limit (V : Type) (lim : Order.IsSuccLimit δ)
    (sat : letI := model H; W ⊨ Auxiliary.graphTheory) :
    #(extensionsAtOn V (graphSegmentAt H δ)) =
      if min (processRank H).card δ.card ≤ #V then
        if processRank H < δ then 1 else Cardinal.lift.{1} (Order.succ (min #V 𝔠))
      else 0 := by
  rcases lt_or_ge (processRank H) δ with low | ge
  · rw [min_eq_left (Ordinal.card_le_card low.le),ite_eq_left low]
    exact extensionsAtOn_card_of_low V lim sat low
  rw [min_eq_right (Ordinal.card_le_card ge),ite_eq_right ge.not_gt]
  have hp : graphSegmentAt H δ ∈ highSegmentsAt δ := ⟨W,H,sat,ge,rfl⟩
  split
  · rename_i room
    exact extensionsAtOn_count_of_high V lim sat ge room
  rename_i small
  simp [extensionsAtOn_empty_of_small V lim hp (lt_of_not_ge small)]

end VCSimpler.FO.TriangleGraph.Wide
