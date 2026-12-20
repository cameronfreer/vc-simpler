module

public import VCSimpler.FO.GraphLimitSpectrum

/-! # The unique extension of minimum internal rank at a limit

A high segment has an extension with both ranks equal to the cut.
At ω this is the prime process. Above ω, exhaust a survivor system
at the limit obtained by removing the initial rank shift.
-/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open HubFormulas Ordinal Cardinal

variable {δ : Ordinal.{0}} {p : SegmentAt δ}

theorem mem_segmentsAtOn_iff_of_high (V : Type) (lim : Order.IsSuccLimit δ)
    (hp : p ∈ highSegmentsAt δ) : p ∈ segmentsAtOn V δ ↔ δ.card ≤ #V := by
  obtain ⟨W,G,sat,high,rfl⟩ := hp
  rw [graphSegmentAt_mem_on_iff V lim sat,min_eq_right (Ordinal.card_le_card high)]

/-- Agreement at the limit identifies any two extensions whose internal
ranks are the cut, even for different carriers. -/
theorem extensionsAt_internal_subsingleton (lim : Order.IsSuccLimit δ) (p : SegmentAt δ) :
    (extensionsAt p ∩ internalProcesses δ).Subsingleton := by
  rintro _ ⟨⟨V,G,sat,s,rfl⟩,g⟩ _ ⟨⟨W,H,t,u,rfl⟩,h⟩
  let := model G
  let := model H
  exact (graphProcess_eq_iff sat).mpr ⟨sat,potentialIso_of_internal_le_limit lim
    ((mem_internalProcesses_iff G sat).mp g).le ((mem_internalProcesses_iff H t).mp h).le
    ((graphSegmentAt_eq_iff G H lim).mp (s.trans u.symm))⟩

/-- The extension at the first limit is the process of the prime model. -/
theorem extensionsAt_internal_omega {p : SegmentAt ω} (hp : p ∈ graphSegmentsAt ω) :
    ∃ M : NatModel Auxiliary.graphTheory, Auxiliary.PrimeModel.GraphCandidate M.graph ∧
      extensionsAt p ∩ internalProcesses ω = {graphProcess M.graph} := by
  obtain ⟨V,G,sat,rfl⟩ := hp
  obtain ⟨M,prime,eq⟩ := internalProcesses_omega
  refine ⟨M,prime,?_⟩
  rw [eq,Set.inter_eq_self_of_subset_right]
  exact Set.singleton_subset_iff.mpr ⟨ℕ,M.graph,M.satisfies,segmentAt_omega M.satisfies sat,rfl⟩

private theorem minimum_extension_exists (lim : Order.IsSuccLimit δ)
    (hp : p ∈ highSegmentsAt δ) : (extensionsAt p ∩ internalProcesses δ).Nonempty := by
  obtain ⟨V,H,sat,high,rfl⟩ := hp
  rcases (omega0_le_of_isSuccLimit lim).eq_or_lt with rfl | gt
  · obtain ⟨M,_,eq⟩ := extensionsAt_internal_omega (p := graphSegmentAt H ω) ⟨V,H,sat,rfl⟩
    rw [eq]
    exact Set.singleton_nonempty _
  let α := δ - (ω + 1)
  have l : Order.IsSuccLimit α := isSuccLimit_sub lim.isSuccPrelimit (lim.add_one_lt gt)
  have shift : ω + 1 + α = δ := Ordinal.add_sub_cancel_of_le (Order.add_one_le_iff.mpr gt)
  have fit : α.card ≤ min #V 𝔠 :=
    (Ordinal.card_le_card ((Ordinal.sub_le_self _ _).trans high)).trans (rank_cards_le sat).1
  obtain ⟨G,t,unused,_,rank,internal,_⟩ := exhausted_graph V α
    (aleph0_le_card.mpr (omega0_le_of_isSuccLimit l)) (fit.trans (min_le_right _ _))
    (fit.trans (min_le_left _ _)) (Auxiliary.unusedCount H)
  rw [ite_eq_left l,shift] at internal
  exact ⟨_,⟨V,G,t,(graphSegmentAt_eq_iff_of_limit lim t sat).mpr
    (.inr (.inr ⟨(rank.trans shift).ge,high,unused⟩)),rfl⟩,
    (mem_internalProcesses_iff G t).mpr internal⟩

/-- Restricting to a sufficiently large carrier preserves the entire
fibre at internal rank δ. -/
theorem extensionsAtOn_internal_eq (V : Type) (p : SegmentAt δ) (room : δ.card ≤ #V) :
    extensionsAtOn V p ∩ internalProcesses δ = extensionsAt p ∩ internalProcesses δ := by
  refine Set.Subset.antisymm (Set.inter_subset_inter_left _ (extensionsAtOn_subset V p)) ?_
  rintro _ ⟨⟨W,G,sat,s,rfl⟩,h⟩
  have le := (processRank_le_internalRank G).trans_eq ((mem_internalProcesses_iff G sat).mp h)
  obtain ⟨H,t,eq⟩ := (graphProcess_mem_on_iff sat V).mpr ((Ordinal.card_le_card le).trans room)
  exact ⟨⟨H,t,(segmentAt_eq_of_process_eq δ t eq).trans s,eq⟩,h⟩

/-- Every high segment at a nonzero limit has exactly one full extension
of internal rank δ. The same process occurs on every carrier of size
at least the cardinality of δ. -/
theorem extensionsAt_internal_limit (lim : Order.IsSuccLimit δ) (hp : p ∈ highSegmentsAt δ) :
    ∃ q : Process, extensionsAt p ∩ internalProcesses δ = {q} ∧
      ∀ V : Type, δ.card ≤ #V → extensionsAtOn V p ∩ internalProcesses δ = {q} := by
  obtain ⟨q,hq⟩ := minimum_extension_exists lim hp
  have eq := (extensionsAt_internal_subsingleton lim p).eq_singleton_of_mem hq
  exact ⟨q,eq,fun V room => (extensionsAtOn_internal_eq V p room).trans eq⟩

end VCSimpler.FO.TriangleGraph.Wide
