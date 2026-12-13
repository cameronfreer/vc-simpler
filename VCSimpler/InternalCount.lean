module

public import VCSimpler.Survivors

/-! # Counts for the two internal ranks at process rank ω₁ -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Reading UncountableModel Chart

universe u

theorem process_iff_internal (X : Model.{u}) :
    AtProcess X ↔ AtInternal first X ∨ AtInternal (first + 1) X := by
  unfold AtProcess AtInternal
  rw [lift_add_one]
  have lo : processRank X.carrier ≤ internalRank X.carrier :=
    selfStabilizationOrdinal_le_internalScottRank
  have hi : internalRank X.carrier ≤ processRank X.carrier + 1 :=
    internalScottRank_le_succ_selfStabilizationOrdinal
  constructor
  · intro eq
    rw [eq] at lo hi
    exact lo.eq_or_lt.elim (fun h => .inl h.symm)
      (fun h => .inr (le_antisymm hi (Order.add_one_le_iff.mpr h)))
  intro h
  have bounds : Ordinal.lift.{u} first ≤ internalRank X.carrier ∧
      internalRank X.carrier ≤ Ordinal.lift.{u} first + 1 := by
    rcases h with h | h <;> rw [h] <;> exact ⟨by simp,by simp⟩
  apply le_antisymm
  · rw [processRank_def]
    apply Ordinal.iSup_le
    exact fun p => Order.lt_add_one_iff.mp
      ((orbitRank_lt_internalScottRank (L := chartLanguage) p.2).trans_le bounds.2)
  · by_contra! lt
    exact (Ordinal.isSuccLimit_lift.mpr (Cardinal.isSuccLimit_omega 1) |>.add_one_lt lt).not_ge
      (bounds.1.trans hi)

/-- The two internal ranks split the classification at the single code zero. -/
theorem internal_iff_code_zero (X : Model.{u}) (r : AtProcess X) :
    AtInternal first X ↔ processCode (⟦⟨X,r⟩⟧ : Classes AtProcess) = 0 := by
  obtain ⟨l,u⟩ := (process_ge_iff X.base).mp r.ge
  rw [processCode_eq r u,AtInternal,internal_iff_no_top (Cardinal.isSuccLimit_omega 1) u]
  constructor
  · intro free
    apply bot_unique
    apply iSup_le
    intro C
    have h := empty_determines free _ C.chart C.point C.occurs (Set.empty_subset _)
    have m : C.chart.Fixed (emptyMap _) := by
      simpa [Fixed,carrier,emptyMap,indices] using h
    have z := (fixed_empty_iff _ _).mp m
    change (C.chart.topGrade : ℕ∞) ≤ 0
    simp [z]
  · intro bound x hx
    obtain ⟨C,o⟩ := singleton_occurs u.1 x
    have le := o.bound
    have zero : C.topGrade = 0 := ENat.natCast_inj.mp
      ((bot_unique (le.trans_eq bound)).trans (Nat.cast_zero.symm))
    have empty := C.tables.grade_eq_zero_iff.mp zero
    have mem := mem_finalTop.mpr ((o.2 0).symm.trans hx)
    simp [empty] at mem

theorem internal_unique {X Y : Model.{u}} (x : AtInternal first X) (y : AtInternal first Y) :
    PotentialIso (L := chartLanguage) X.carrier Y.carrier := by
  have rx := (process_iff_internal X).mpr (.inl x)
  have ry := (process_iff_internal Y).mpr (.inl y)
  exact Quotient.exact (processCode_injective (((internal_iff_code_zero X rx).mp x).trans
    ((internal_iff_code_zero Y ry).mp y).symm))

theorem Example.internal {K} (s : Example.{u} K) : AtInternal first s.X ↔ K = 0 := by
  rw [internal_iff_code_zero s.X s.rank,processCode_eq s.rank s.recv,s.grade]

theorem Example.rank_zero (s : Example.{u} 0) : AtInternal first s.X :=
  s.internal.mpr rfl

theorem Example.rank_positive {K : ℕ} (s : Example.{u} ↑(K+1)) : AtInternal (first + 1) s.X :=
  ((process_iff_internal s.X).mp s.rank).resolve_left (mt s.internal.mp (by simp))

/-- There is a single class in which no tuple attains the process rank. -/
theorem internal_count : Cardinal.mk (Classes (AtInternal.{u} ω₁)) = 1 := by
  let s := Classical.choice (examples.{u} 0)
  have : Nonempty (Classes (AtInternal.{u} first)) := ⟨⟦⟨s.X,s.rank_zero⟩⟧⟩
  have : Subsingleton (Classes (AtInternal.{u} first)) := by
    constructor
    intro a b
    rw [← Quotient.out_eq a,← Quotient.out_eq b]
    exact Quotient.sound (internal_unique a.out.property b.out.property)
  exact Cardinal.mk_eq_one (Classes (AtInternal.{u} first))

/-- Countably infinitely many classes have a tuple of rank ω₁. -/
theorem successor_count :
    Cardinal.mk (Classes (AtInternal.{u} (ω₁ + 1))) = Cardinal.aleph0 := by
  let Q := Classes (AtInternal.{u} (first + 1))
  have small := countable_process.{u}
  let forget (a : Q) : Classes AtProcess.{u} :=
    ⟦⟨a.out.val,(process_iff_internal _).mpr (.inr a.out.property)⟩⟧
  have : Countable Q := by
    apply Function.Injective.countable (f := forget)
    intro a b eq
    rw [← Quotient.out_eq a,← Quotient.out_eq b]
    have same : PotentialIso (L := chartLanguage) a.out.val.carrier b.out.val.carrier := Quotient.exact eq
    exact Quotient.sound same
  let s (n : ℕ) := Classical.choice (examples.{u} ↑(n+1))
  let code (n : ℕ) : Q := ⟦⟨(s n).X,(s n).rank_positive⟩⟧
  have : Infinite Q := by
    apply Infinite.of_injective code
    intro i j h
    have pot : PotentialIso (L := chartLanguage) (s i).X.carrier (s j).X.carrier := Quotient.exact h
    have equal : (⟦⟨(s i).X,(s i).rank⟩⟧ : Classes AtProcess) = ⟦⟨(s j).X,(s j).rank⟩⟧ :=
      Quotient.sound pot
    have same := congrArg processCode equal
    rw [processCode_eq _ (s i).recv,processCode_eq _ (s j).recv,(s i).grade,(s j).grade] at same
    exact Nat.succ.inj (ENat.natCast_inj.mp same)
  exact Cardinal.mk_eq_aleph0 Q

end VCSimpler.Scott
