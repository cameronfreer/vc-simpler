module

public import VCSimpler.GeneratedDepth
public import VCSimpler.FiniteOrbitBound

/-! # Scott processes of every infinite rank below ω₂ -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Reading Reading.Context UncountableModel Cardinal

universe u

variable {M : Type u} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

/-- Once finite closures are visible, the generic model for any grade
bound stabilizes precisely at the stage carrying that bound. -/
theorem rank_at_infinite (inf : ω ≤ ξ) (r : Receiver ξ l) :
    processRank M = Ordinal.lift.{u} ξ ↔ ExactAbove l ∅ (boundedClass ξ (gradeBound ξ l)) := by
  constructor
  · exact fun h => r.generic_of_stable ((process_le _).mp h.le)
  intro g
  refine le_antisymm ((process_le _).mpr ?_) (reached_le_rank r)
  rw [selfStabilizesCompletely_def]
  intro n a b
  exact ⟨fun h => ((depth_iff_match_infinite inf r r).mp h).all_of_generic g r.1 _,
    fun h => h.mono le_self_add⟩

/-- There are exactly countably infinitely many distinct Scott processes
of each infinite rank below ω₂, including successor ranks. -/
theorem infinite_rank_count (w : Stage) (inf : ω ≤ w.ξ) :
    #(Classes (AtRank.{u} w.ξ)) = ℵ₀ := by
  let s (K : ℕ∞) := Classical.choice (samples.{u} w K)
  have r (K) : AtRank w.ξ (s K).X :=
    (rank_at_infinite inf (s K).recv).mpr ((s K).grade.symm ▸ (s K).generic)
  let q (K) : Classes (AtRank.{u} w.ξ) := ⟦⟨(s K).X,r K⟩⟧
  have inj : Function.Injective q := fun i j eq => ((s i).same (s j)).mp (Quotient.exact eq)
  let := countable_at_rank.{u} w.ξ
  let := Infinite.of_injective (fun i : ℕ => q ↑i) (fun _ _ h => ENat.natCast_inj.mp (inj h))
  exact Cardinal.mk_eq_aleph0 _

/-- At a successor the supremum of tuple ranks must be attained. -/
theorem internal_of_successor (δ : Ordinal.{0}) (X : Model.{u}) (h : AtRank (δ+1) X) :
    AtInternal (δ+1+1) X := by
  unfold AtRank at h
  unfold AtInternal
  rw [lift_add_one] at h
  rw [lift_add_one, lift_add_one]
  apply le_antisymm (internalScottRank_le_succ_selfStabilizationOrdinal.trans_eq
    (congrArg (· + 1) h))
  apply Order.add_one_le_iff.mpr
  by_contra! le
  have small : processRank X.carrier ≤ Ordinal.lift.{u} δ := by
    rw [processRank_def]
    apply Ordinal.iSup_le
    exact fun p => Order.lt_add_one_iff.mp
      ((orbitRank_lt_internalScottRank (L := chartLanguage) p.2).trans_le le)
  exact (lt_add_one _).not_ge (h ▸ small)

/-- At the successor of any infinite rank, the positive grade bounds give
infinitely many internal-rank classes. -/
theorem internal_count_after_infinite (w : Stage) (inf : ω ≤ w.ξ) :
    #(Classes (AtInternal.{u} (w.ξ + 1))) = ℵ₀ := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit w.ξ with z | ⟨δ,eq⟩ | lim
  · exact (omega0_pos.not_ge (inf.trans_eq z)).elim
  · have f : ∀ X : Model.{u}, AtRank w.ξ X → AtInternal (w.ξ+1) X := by
      rw [← eq]
      exact internal_of_successor δ
    let F : Classes (AtRank.{u} w.ξ) → Classes (AtInternal.{u} (w.ξ+1)) :=
      Quotient.map' (fun a => ⟨a.val, f _ a.property⟩) (fun _ _ h => h)
    have inj : Function.Injective F := by
      intro a b
      refine Quotient.inductionOn₂ a b ?_
      exact fun x y e => Quotient.sound (show PotentialIso (L := chartLanguage)
        x.val.carrier y.val.carrier from Quotient.exact e)
    let := countable_at_internal.{u} (w.ξ+1)
    exact le_antisymm mk_le_aleph0 ((infinite_rank_count w inf).ge.trans (mk_le_of_injective inj))
  · exact internal_count_after_limit w lim

/-- No process of a model has rank at or above ω₂. -/
theorem no_rank_at_or_above_second (δ : Ordinal.{0}) (large : ω_ 2 ≤ δ) :
    #(Classes (AtRank.{u} δ)) = 0 := by
  have empty (q : Classes (AtRank.{u} δ)) : False :=
    (process_lt_second q.out.val.base).not_ge
      ((Ordinal.lift_le.mpr large).trans_eq (show AtRank δ q.out.val from q.out.property).symm)
  exact Cardinal.mk_eq_zero_iff.mpr ⟨empty⟩

/-- A terminal stage strictly below a limit greater than ω stabilizes before
the limit. Finite stages use the bound ω. Infinite stages take only finitely
many extra moves, independently of the tuple. -/
theorem reaches_of_limit_rank {δ : Ordinal.{0}} (lim : Order.IsSuccLimit δ) (big : ω < δ)
    (X : Model.{u}) (rank : AtRank δ X) : Reaches X.carrier δ := by
  apply X.base.to_cut
  rintro α lt ⟨_,r⟩
  by_contra stop
  have ge : Ordinal.lift.{u} δ ≤ processRank X.carrier := rank.ge
  rcases lt_or_ge α ω with small | inf
  · have h := (process_le _).mpr (terminal_stable r stop)
    have le := Ordinal.lift_le.mp (ge.trans h)
    rw [add_omega0 small] at le
    exact big.not_ge le
  obtain ⟨k,h⟩ := terminal_uniform_bound r stop inf
  exact (lim.add_natCast_lt lt k).not_ge (Ordinal.lift_le.mp (ge.trans h))

/-- For any limit greater than ω there is just one process in which
the supremum of tuple ranks is that limit and is not attained. -/
theorem internal_count_at_large_limit (w : Stage) (lim : Order.IsSuccLimit w.ξ)
    (big : ω < w.ξ) : #(Classes (AtInternal.{u} w.ξ)) = 1 := by
  let s := Classical.choice (samples.{u} w 0)
  let Q := Classes (AtInternal.{u} w.ξ)
  have : Nonempty Q := ⟨⟦⟨s.X,(internal_iff_grade_zero lim s.recv).mpr s.grade⟩⟧⟩
  have sample (q : Q) : PotentialIso (L := chartLanguage) q.out.val.carrier s.X.carrier := by
    obtain ⟨_,r⟩ := reaches_of_limit_rank lim big q.out.val
      ((process_iff_internal_limit lim _).mpr (.inl q.out.property))
    have pa := exact_above_determining r (empty_determines
      ((internal_iff_no_top lim r).mp q.out.property))
    have pb := exact_above_determining s.recv (empty_determines
      ((internal_iff_no_top lim s.recv).mp ((internal_iff_grade_zero lim s.recv).mpr s.grade)))
    exact potential_of_exact_empty r.1 s.recv.1 pa pb
  have : Subsingleton Q := by
    constructor
    intro a b
    rw [← Quotient.out_eq a,← Quotient.out_eq b]
    exact Quotient.sound ((sample a).trans (sample b).symm)
  exact mk_eq_one Q

end VCSimpler.Scott
