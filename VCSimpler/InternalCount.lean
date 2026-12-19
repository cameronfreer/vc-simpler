module

public import VCSimpler.Survivors
public import VCSimpler.TotalCount

/-! # Counting internal ranks at and after a limit -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Reading UncountableModel Chart Cardinal

universe u

theorem process_iff_internal_limit {ξ : Ordinal.{0}} (lim : Order.IsSuccLimit ξ) (X : Model.{u}) :
    AtRank ξ X ↔ AtInternal ξ X ∨ AtInternal (ξ + 1) X := by
  unfold AtRank AtInternal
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
  have bounds : Ordinal.lift.{u} ξ ≤ internalRank X.carrier ∧
      internalRank X.carrier ≤ Ordinal.lift.{u} ξ + 1 := by
    rcases h with h | h <;> rw [h] <;> exact ⟨by simp,by simp⟩
  apply le_antisymm
  · rw [processRank_def]
    apply Ordinal.iSup_le
    exact fun p => Order.lt_add_one_iff.mp
      ((orbitRank_lt_internalScottRank (L := chartLanguage) p.2).trans_le bounds.2)
  · by_contra! lt
    exact (Ordinal.isSuccLimit_lift.mpr lim |>.add_one_lt lt).not_ge
      (bounds.1.trans hi)


theorem process_iff_internal (X : Model.{u}) :
    AtProcess X ↔ AtInternal first X ∨ AtInternal (first + 1) X :=
  process_iff_internal_limit (Cardinal.isSuccLimit_omega 1) X

theorem internal_iff_grade_zero {ξ : Ordinal.{0}} (lim : Order.IsSuccLimit ξ)
    {X : Model.{u}} {l : X.carrier → Stamp} (u : Receiver ξ l) :
    AtInternal ξ X ↔ Context.gradeBound ξ l = 0 := by
  rw [AtInternal,internal_iff_no_top lim u]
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

/-- The two internal ranks split the classification at the single code zero. -/
theorem internal_iff_code_zero (X : Model.{u}) (r : AtProcess X) :
    AtInternal first X ↔ processCode (⟦⟨X,r⟩⟧ : Classes AtProcess) = 0 := by
  obtain ⟨l,u⟩ := (process_ge_iff X.base).mp r.ge
  rw [processCode_eq r u,internal_iff_grade_zero (Cardinal.isSuccLimit_omega 1) u]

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

/-- The internal rank is either the process rank or its successor.
At most countably many process classes can therefore occur at any one
internal rank. -/
theorem countable_at_internal (δ : Ordinal.{0}) :
    Countable (Classes (AtInternal.{u} δ)) := by
  let S := {ξ : Ordinal.{0} | ξ ≤ δ ∧ δ ≤ ξ + ω}
  have : Countable S := (countable_heights δ).to_subtype
  let Q := Classes (AtInternal.{u} δ)
  have witness (q : Q) : ∃ i : S, AtRank i.val q.out.val := by
    obtain ⟨ξ,_,eq⟩ := Ordinal.lt_lift_iff.mp (process_lt_second q.out.val.base)
    have d : internalRank q.out.val.carrier = Ordinal.lift.{u} δ := q.out.property
    have lo : processRank q.out.val.carrier ≤ internalRank q.out.val.carrier :=
      selfStabilizationOrdinal_le_internalScottRank
    have hi : internalRank q.out.val.carrier ≤ processRank q.out.val.carrier + 1 :=
      internalScottRank_le_succ_selfStabilizationOrdinal
    rw [d,← eq,← lift_add_one] at hi
    rw [← eq,d] at lo
    exact ⟨⟨ξ,Ordinal.lift_le.mp lo,
      (Ordinal.lift_le.mp hi).trans (add_le_add_right (by simpa using (natCast_lt_omega0 1).le) _)⟩,eq.symm⟩
  choose index rank using witness
  have (i : S) := countable_at_rank.{u} i.val
  let code (q : Q) : Σ i : S, Classes (AtRank.{u} i.val) := ⟨index q,⟦⟨q.out.val, rank q⟩⟧⟩
  let forget (p : Σ i : S, Classes (AtRank.{u} i.val)) : AllProcesses.{u} :=
    ⟦⟨p.2.out.val,trivial⟩⟧
  have same (q : Q) : forget (code q) = ⟦⟨q.out.val,trivial⟩⟧ :=
    Quotient.sound (show PotentialIso (L := chartLanguage) (code q).2.out.val.carrier
      q.out.val.carrier from Quotient.exact (Quotient.out_eq (code q).2))
  apply Function.Injective.countable (f := code)
  intro q r eq
  have h := (same q).symm.trans ((congrArg forget eq).trans (same r))
  rw [← Quotient.out_eq q,← Quotient.out_eq r]
  exact Quotient.sound (show PotentialIso (L := chartLanguage) q.out.val.carrier r.out.val.carrier
    from Quotient.exact h)

/-- For a cut closed under addition of ω, the process rank forces reception
at the cut. Internal rank equal to the cut leaves no surviving point. -/
theorem internal_count_at_cut (w : Stage) (lim : Order.IsSuccLimit w.ξ)
    (closed : ∀ β < w.ξ, β + ω < w.ξ) :
    #(Classes (AtInternal.{u} w.ξ)) = 1 := by
  let s := Classical.choice (samples.{u} w 0)
  let Q := Classes (AtInternal.{u} w.ξ)
  have : Nonempty Q := ⟨⟦⟨s.X,(internal_iff_grade_zero lim s.recv).mpr s.grade⟩⟧⟩
  have : Subsingleton Q := by
    constructor
    intro a b
    obtain ⟨l,r,_⟩ := (rank_eq_cut_iff lim closed a.out.val.base).mp
      ((process_iff_internal_limit lim _).mpr (.inl a.out.property))
    obtain ⟨k,v,_⟩ := (rank_eq_cut_iff lim closed b.out.val.base).mp
      ((process_iff_internal_limit lim _).mpr (.inl b.out.property))
    have pa := exact_above_determining r (empty_determines
      ((internal_iff_no_top lim r).mp a.out.property))
    have pb := exact_above_determining v (empty_determines
      ((internal_iff_no_top lim v).mp b.out.property))
    rw [← Quotient.out_eq a,← Quotient.out_eq b]
    exact Quotient.sound (potential_of_exact_empty r.1 v.1 pa pb)
  exact mk_eq_one Q

/-- Every nonzero limit below ω₂ gives infinitely many distinct positive
bounds, hence countably many classes at the following internal rank. -/
theorem internal_count_after_limit (w : Stage) (lim : Order.IsSuccLimit w.ξ) :
    #(Classes (AtInternal.{u} (w.ξ + 1))) = ℵ₀ := by
  let Q := Classes (AtInternal.{u} (w.ξ + 1))
  let := countable_at_internal.{u} (w.ξ + 1)
  let s (n : ℕ) := Classical.choice (samples.{u} w ↑(n+1))
  have good (n) : AtInternal (w.ξ+1) (s n).X := by
    have rank := (rank_at_limit lim (s n).recv).mpr ((s n).grade.symm ▸ (s n).generic)
    apply ((process_iff_internal_limit lim _).mp rank).resolve_left
    rw [internal_iff_grade_zero lim (s n).recv, (s n).grade]
    simp
  let code (n : ℕ) : Q := ⟦⟨(s n).X,good n⟩⟧
  have : Infinite Q := by
    apply Infinite.of_injective code
    intro i j h
    exact Nat.succ.inj (ENat.natCast_inj.mp (((s i).same (s j)).mp (Quotient.exact h)))
  exact Cardinal.mk_eq_aleph0 Q

private noncomputable def omegaOneStage : Stage :=
  ⟨first,omega_pos 1,omega_lt_omega.mpr one_lt_two⟩

/-- There is a single class in which no tuple attains the process rank ω₁. -/
theorem internal_count : Cardinal.mk (Classes (AtInternal.{u} ω₁)) = 1 :=
  internal_count_at_cut omegaOneStage (isSuccLimit_omega 1)
    (fun _ lt => isPrincipal_add_omega 1 lt omega0_lt_omega_one)

/-- Countably infinitely many classes have a tuple of rank ω₁ at process rank ω₁. -/
theorem successor_count :
    Cardinal.mk (Classes (AtInternal.{u} (ω₁ + 1))) = Cardinal.aleph0 :=
  internal_count_after_limit omegaOneStage (isSuccLimit_omega 1)

end VCSimpler.Scott
