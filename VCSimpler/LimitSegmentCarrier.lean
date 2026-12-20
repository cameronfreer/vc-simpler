module

public import VCSimpler.LimitSegmentsLevels
public import VCSimpler.CountableProcess
public import VCSimpler.EveryClass

/-! # Carrier sizes of full processes and their limit segments

A full process of rank r can be realized on precisely the carriers of
size between |r| and ℵ₁. Keeping just the levels below a nonzero limit δ
changes the lower endpoint to the smaller of |r| and |δ|.
-/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Reading Ordinal Cardinal FirstOrder FirstOrder.Language

universe u

private theorem card_le_countable {α : Ordinal.{u}} : α.card ≤ ℵ₀ ↔ α < ω₁ := by
  rw [Ordinal.card_le_iff,succ_aleph0,ord_aleph]

/-- Both bounds hold for every presentation of the sentence. -/
theorem processRank_card_le (M : Model.{u}) :
    (processRank M.carrier).card ≤ #M.carrier ∧ #M.carrier ≤ ℵ₁ := by
  have law := M.base.choose_spec.1
  refine ⟨?_,law.card_le⟩
  rcases law.card_le.eq_or_lt with eq | lt
  · rw [eq,Ordinal.card_le_aleph_iff,one_add_one_eq_two]
    simpa using process_lt_second M.base
  · have := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp lt)
    have := law.infinite
    rw [mk_eq_aleph0 M.carrier,card_le_countable]
    exact selfStabilizationOrdinal_lt_omega_one (L := chartLanguage) M.carrier

/-- Transport to a small copy to apply the countable presentation theorem. -/
private theorem present_nat (M : Model.{u}) (low : processRank M.carrier < ω₁) :
    ∃ s : chartLanguage.Structure ℕ, InScottClass M s := by
  have : Small.{0} M.carrier := small_of_lift_mk_le_lift (c := (ℵ₁ : Cardinal.{0}))
    (by simpa using (processRank_card_le M).2)
  let e := equivShrink.{0} M.carrier
  let : chartLanguage.Structure (Shrink.{0} M.carrier) := e.inducedStructure
  let f : M.carrier ≃[chartLanguage] Shrink.{0} M.carrier := e.inducedStructureEquiv
  let N : Model.{0} := ⟨Shrink.{0} M.carrier,inferInstance,
    (StrongHomClass.realize_sentenceInf f Coding.sentence).mp M.sat⟩
  have small : processRank N.carrier < ω₁ := by
    apply lt_of_not_ge
    intro high
    have reaches := (process_ge_iff N.base).mp (by simpa using high)
    have ge := (process_ge_iff M.base).mpr ((reaches_iso f _).mpr reaches)
    exact low.not_ge (by simpa using ge)
  obtain ⟨s,sat,same⟩ := (countable_representative_iff N).mp small
  let := s
  exact ⟨s,sat,same.trans f.symm.potentialIso⟩

private theorem transport_presentation {Y : Type} {X : Type u} {M : Model.{u}}
    (e : Y ≃ X) {s : chartLanguage.Structure Y} (h : InScottClass M s) :
    ∃ N : Model.{u}, N.carrier = X ∧ PotentialIso (L := chartLanguage) N.carrier M.carrier := by
  let := s
  let : chartLanguage.Structure X := e.inducedStructure
  let f : Y ≃[chartLanguage] X := e.inducedStructureEquiv
  exact ⟨⟨X,inferInstance,(StrongHomClass.realize_sentenceInf f Coding.sentence).mp h.1⟩,
    rfl,f.symm.potentialIso.trans h.2⟩

/-- Exact criterion for realizing a full process on a prescribed type. -/
theorem process_realized_on_iff (M : Model.{u}) (X : Type u) :
    (∃ N : Model.{u}, N.carrier = X ∧ PotentialIso (L := chartLanguage) N.carrier M.carrier) ↔
      (processRank M.carrier).card ≤ #X ∧ #X ≤ ℵ₁ := by
  constructor
  · rintro ⟨N,rfl,same⟩
    rw [← (ranks_of_potential same).1]
    exact processRank_card_le N
  rintro ⟨room,cap⟩
  rcases cap.eq_or_lt with eq | lt
  · let Y := (ω₁ : Ordinal.{0}).ToType
    have size : #Y = ℵ₁ := by simp [Y]
    obtain ⟨e⟩ := lift_mk_eq'.mp (show Cardinal.lift.{u} #Y = Cardinal.lift.{0} #X by
      simp [size,eq])
    obtain ⟨q⟩ := mk_ne_zero_iff.mp ((maximal_every_class size M).trans_ne (power_ne_zero _ two_ne_zero))
    exact transport_presentation e q.out.property
  · have size : #X = ℵ₀ := le_antisymm (lt_aleph_one_iff.mp lt)
      ((aleph0_le_card.mpr (omega_le_process M)).trans room)
    obtain ⟨e⟩ := lift_mk_eq'.mp (show Cardinal.lift.{u} #ℕ = Cardinal.lift.{0} #X by
      simp [size])
    obtain ⟨_,h⟩ := present_nat M (card_le_countable.mp (room.trans_eq size))
    exact transport_presentation e h

private theorem size_iff {P : Model.{u} → Prop} {μ : Cardinal.{u}}
    (onType : ∀ X : Type u, (∃ N : Model.{u}, N.carrier = X ∧ P N) ↔ μ ≤ #X ∧ #X ≤ ℵ₁)
    (κ : Cardinal.{u}) :
    (∃ N : Model.{u}, #N.carrier = κ ∧ P N) ↔ μ ≤ κ ∧ κ ≤ ℵ₁ := by
  constructor
  · rintro ⟨N,rfl,h⟩
    exact (onType N.carrier).mp ⟨N,rfl,h⟩
  · intro bounds
    obtain ⟨N,eq,h⟩ := (onType κ.out).mpr (by rwa [mk_out])
    exact ⟨N,by rw [eq,mk_out],h⟩

/-- Exact interval of cardinalities for one full process. -/
theorem process_realized_size_iff (M : Model.{u}) (κ : Cardinal.{u}) :
    (∃ N : Model.{u}, #N.carrier = κ ∧ PotentialIso (L := chartLanguage) N.carrier M.carrier) ↔
      (processRank M.carrier).card ≤ κ ∧ κ ≤ ℵ₁ :=
  size_iff (process_realized_on_iff M) κ

namespace LimitSegments

variable {δ : Ordinal.{0}}

/-- A fixed carrier realizes the levels of M strictly below a nonzero
limit δ exactly when it meets the truncated rank bound and the size cap. -/
theorem realized_on_iff (lim : Order.IsSuccLimit δ) (M : Model.{u}) (X : Type u) :
    (∃ N : Model.{u}, N.carrier = X ∧ levels δ N = levels δ M) ↔
      min (processRank M.carrier).card (Cardinal.lift.{u} δ.card) ≤ #X ∧ #X ≤ ℵ₁ := by
  constructor
  · rintro ⟨N,rfl,eq⟩
    refine ⟨?_,(processRank_card_le N).2⟩
    rcases (initial_iff lim N M).mp ((levels_eq_iff δ N M).mp eq) with same | both
    · rw [← (ranks_of_potential same).1]
      exact (min_le_left _ _).trans (processRank_card_le N).1
    · exact (min_le_right _ _).trans both.1.choose_spec.card_ge
  rintro ⟨room,cap⟩
  by_cases fits : (processRank M.carrier).card ≤ #X
  · obtain ⟨N,eq,same⟩ := (process_realized_on_iff M X).mpr ⟨fits,cap⟩
    exact ⟨N,eq,(levels_eq_iff δ N M).mpr ((initial_iff lim N M).mpr (.inl same))⟩
  -- Only the cut fits. The original process must reach it, and a
  -- zero-bound sample stopping at δ realizes the same levels below δ.
  have cut := (min_le_iff.mp room).resolve_left fits
  have reach : Reaches M.carrier δ := by
    apply M.base.to_cut
    rintro ξ lt ⟨_,r⟩
    by_contra stop
    have le : ξ + ω ≤ δ := by
      apply (Ordinal.add_le_iff omega0_ne_zero).mpr
      intro β hβ
      obtain ⟨n,rfl⟩ := lt_omega0.mp hβ
      exact lim.add_natCast_lt lt n
    apply fits
    rw [Ordinal.lift_card] at cut
    exact (Ordinal.card_le_card (((process_le _).mpr (terminal_stable r stop)).trans
      (Ordinal.lift_le.mpr le))).trans cut
  have lt : δ < ω_ 2 := lt_of_not_ge fun ge => misses_second (reach.below ge)
  obtain ⟨s⟩ := samples.{u} ⟨δ,lim.pos,lt⟩ 0
  have rank : processRank s.X.carrier = Ordinal.lift.{u} δ :=
    (rank_at_limit lim s.recv).mpr (s.grade.symm ▸ s.generic)
  obtain ⟨N,eq,same⟩ := (process_realized_on_iff s.X X).mpr
    ⟨by rwa [rank,← Ordinal.lift_card],cap⟩
  have mid := (levels_eq_iff δ N s.X).mpr ((initial_iff lim N s.X).mpr (.inl same))
  exact ⟨N,eq,mid.trans ((levels_eq_iff δ s.X M).mpr
    ((initial_iff lim s.X M).mpr (.inr ⟨⟨_,s.recv⟩,reach⟩)))⟩

/-- Exact interval of cardinalities realizing this segment, including δ = ω. -/
theorem realized_size_iff (lim : Order.IsSuccLimit δ) (M : Model.{u}) (κ : Cardinal.{u}) :
    (∃ N : Model.{u}, #N.carrier = κ ∧ levels δ N = levels δ M) ↔
      min (processRank M.carrier).card (Cardinal.lift.{u} δ.card) ≤ κ ∧ κ ≤ ℵ₁ :=
  size_iff (realized_on_iff lim M) κ

end LimitSegments
end VCSimpler.Scott
