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

theorem Example.rank_zero (s : Example.{u} 0) : AtInternal first s.X := by
  apply (internal_iff_no_top s.recv s.rank).mpr
  intro x hx
  obtain ⟨C,o⟩ := singleton_occurs s.recv.1 x
  have empty := C.tables.grade_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (s.bound o))
  have mem := mem_finalTop.mpr ((o.2 0).symm.trans hx)
  simp [empty] at mem

theorem Example.rank_positive {K} (s : Example.{u} (K+1)) : AtInternal (first + 1) s.X := by
  refine ((process_iff_internal s.X).mp s.rank).resolve_left fun h => ?_
  obtain ⟨xs,occ⟩ := s.point 1 (Nat.succ_pos K)
  exact (internal_iff_no_top s.recv s.rank).mp h (xs 0) (occ.2 0)

theorem internal_unique {X Y : Model.{u}} (x : AtInternal first X) (y : AtInternal first Y) :
    PotentialIso (L := chartLanguage) X.carrier Y.carrier := by
  have rx := (process_iff_internal X).mpr (.inl x)
  have ry := (process_iff_internal Y).mpr (.inl y)
  obtain ⟨l,hl⟩ := (terminal_of_process X.base rx).1
  obtain ⟨k,hk⟩ := (terminal_of_process Y.base ry).1
  have dx := empty_determines ((internal_iff_no_top hl rx).mp x)
  have dy := empty_determines ((internal_iff_no_top hk ry).mp y)
  let E := Generic.uniform first 0
  exact (compare_exact_above hl.1 hk.1 (exact_above_determining hl dx)
    (exact_above_determining hk dy) E Fin.elim0 Fin.elim0
    ⟨names_empty hl.1,fun i => Fin.elim0 i⟩ ⟨names_empty hk.1,fun i => Fin.elim0 i⟩
    (Set.empty_subset _) (Set.empty_subset _)).1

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
  let s (n : ℕ) := Classical.choice (examples.{u} (n+1))
  let code (n : ℕ) : Q := ⟦⟨(s n).X,(s n).rank_positive⟩⟧
  have : Infinite Q := Infinite.of_injective code fun i j h =>
    Nat.succ.inj ((s i).distinguish (s j) (Quotient.exact h))
  exact Cardinal.mk_eq_aleph0 Q

end VCSimpler.Scott
