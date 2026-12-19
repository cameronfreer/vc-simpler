module

public import VCSimpler.FO.GraphSegmentFibres

/-! # Minimum carrier and internal rank for a high graph segment -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open Ordinal Cardinal

variable {p : Segment}

/-- Even a presentation with no rank restriction must have uncountable
carrier when its segment is high. -/
theorem mem_segmentsOn_iff_of_high (V : Type) (hp : p ∈ highSegments) :
    p ∈ segmentsOn V ↔ Uncountable V := by
  constructor
  · rintro ⟨G,sat,rfl⟩
    obtain ⟨W,H,t,h,eq⟩ := hp
    have high : ω₁ ≤ processRank G := by
      rcases (segment_eq_iff t sat).mp eq with same | both
      · exact h.trans_eq (congrArg Sigma.fst same)
      exact both.2.1
    exact ⟨fun _ => high.not_gt (processRank_lt_omega_one G)⟩
  · intro h
    rw [← highSegmentsOn_eq V] at hp
    obtain ⟨G,sat,_,eq⟩ := hp
    exact ⟨G,sat,eq⟩

theorem extensionsOn_empty_of_countable (V : Type) [Countable V] (hp : p ∈ highSegments) :
    extensionsOn V p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G,sat,eq,_⟩
  exact ((mem_segmentsOn_iff_of_high V hp).mp ⟨G,sat,eq⟩).not_countable inferInstance

/-- The same unique extension at internal rank ω₁ occurs on every
uncountable carrier. -/
theorem extensions_internal_omega_one (hp : p ∈ highSegments) :
    ∃ q : Process, extensions p ∩ internalProcesses ω₁ = {q} ∧
      ∀ (V : Type) [Uncountable V], extensionsOn V p ∩ internalProcesses ω₁ = {q} := by
  have uniq : (extensions p ∩ internalProcesses ω₁).Subsingleton := by
    rintro _ ⟨⟨V,G,sat,s,rfl⟩,g⟩ _ ⟨⟨W,H,t,u,rfl⟩,h⟩
    rcases (segment_eq_iff sat t).mp (s.trans u.symm) with eq | both
    · exact eq
    exact (process_eq_at_internal_omega_one sat t ((mem_internalProcesses_iff G sat).mp g)
      ((mem_internalProcesses_iff H t).mp h)).mpr both.2.2
  obtain ⟨W,H,t,high,rfl⟩ := hp
  have hit (V : Type) [Uncountable V] :
      (extensionsOn V (graphSegment H) ∩ internalProcesses ω₁).Nonempty := by
    obtain ⟨G,sat,unused,_,rank,internal,_⟩ := exhausted_graph V ω₁
      (by rw [card_omega]; exact aleph0_lt_aleph_one.le)
      (by rw [card_omega]; exact aleph_one_le_continuum)
      (by rw [card_omega]; exact aleph_one_le_iff.mpr aleph0_lt_mk) (Auxiliary.unusedCount H)
    have lim : Order.IsSuccLimit (ω₁ : Ordinal.{0}) := Cardinal.isSuccLimit_omega 1
    rw [ite_eq_left lim, (isPrincipal_add_omega 1).add_eq_right_of_le
      (lim.add_one_lt omega0_lt_omega_one) le_rfl] at internal
    exact ⟨_,⟨G,sat,(highSegment_eq_iff sat t (le_add_self.trans_eq rank.symm) high).mpr unused,
      rfl⟩,(mem_internalProcesses_iff G sat).mpr internal⟩
  have : Uncountable W := ⟨fun _ => high.not_gt (processRank_lt_omega_one H)⟩
  have sub (V : Type) := Set.inter_subset_inter_left (internalProcesses ω₁)
    (extensionsOn_subset V (graphSegment H))
  obtain ⟨q,hq⟩ := hit W
  refine ⟨q,uniq.eq_singleton_of_mem (sub W hq),fun V _ => ?_⟩
  obtain ⟨r,hr⟩ := hit V
  rw [uniq (sub W hq) (sub V hr)]
  exact (uniq.anti (sub V)).eq_singleton_of_mem hr

end VCSimpler.FO.TriangleGraph.Wide
