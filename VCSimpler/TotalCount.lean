module

public import VCSimpler.ProcessCount
public import VCSimpler.Descriptions

/-! # The total process count and the count at arbitrary closed cuts -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Reading Reading.Context UncountableModel Ordinal Cardinal

universe u

theorem Sample.same {ξ K L} (s : Sample.{u} ξ K) (t : Sample.{u} ξ L) :
    PotentialIso (L := chartLanguage) s.X.carrier t.X.carrier ↔ K = L := by
  constructor
  · intro p
    rw [← s.grade,← t.grade]
    exact le_antisymm ((levelLE_iff s.recv t.recv).mp (.of_potential p _))
      ((levelLE_iff t.recv s.recv).mp (.of_potential p.symm _))
  · rintro rfl
    exact potential_of_exact_empty s.recv.1 t.recv.1 s.generic t.generic

theorem Sample.distinct {ξ η K L} (s : Sample.{u} ξ K) (t : Sample.{u} η L)
    (lt : ξ < η) (small : K ≠ ⊤) :
    ¬ PotentialIso (L := chartLanguage) s.X.carrier t.X.carrier := by
  intro p
  have v := receiver_project t.recv (Order.succ_le_of_lt lt)
  have le := (levelLE_iff (receiver_project v (Order.le_succ ξ)) s.recv).mp
    (.of_potential p.symm _)
  rw [successor_unbounded v (fun _ => rfl),s.grade] at le
  exact small (top_unique le)

/-- The empty-top generics at distinct successor stages already give the lower bound. -/
theorem all_processes_count : #AllProcesses.{u} = ℵ_ 2 := by
  apply le_antisymm all_processes_le
  let I := Set.Iio (ω_ (2 : Ordinal.{0}))
  let s (i : I) := Classical.choice (samples.{u}
    ⟨Order.succ i.val,bot_lt_of_lt (Order.lt_succ _),(isSuccLimit_omega 2).succ_lt i.property⟩ 0)
  let q (i : I) : AllProcesses.{u} := ⟦⟨(s i).X,trivial⟩⟧
  have inj : Function.Injective q := by
    intro i j eq
    have p : PotentialIso (L := chartLanguage) (s i).X.carrier (s j).X.carrier := Quotient.exact eq
    rcases lt_trichotomy i j with h|h|h
    · exact ((s i).distinct (s j) (Order.succ_lt_succ h) ENat.zero_ne_top p).elim
    · exact h
    · exact ((s j).distinct (s i) (Order.succ_lt_succ h) ENat.zero_ne_top p.symm).elim
  have h := Cardinal.lift_mk_le_lift_mk_of_injective inj
  unfold I at h
  rw [cardinalMk_Iio,card_omega] at h
  apply Cardinal.lift_le.{1,_}.mp
  simpa only [Cardinal.lift_aleph,Ordinal.lift_ofNat] using h

def AtRank (ξ : Ordinal.{0}) (X : Model.{u}) := processRank X.carrier = Ordinal.lift.{u} ξ

/-- In particular this covers all uncountable cardinals below the size bound,
and also cuts of countable cofinality such as omega squared. -/
theorem cut_count (w : Stage) (lim : Order.IsSuccLimit w.ξ)
    (closed : ∀ α < w.ξ, α + ω < w.ξ) :
    #(Classes (AtRank.{u} w.ξ)) = ℵ₀ := by
  let s (K : ℕ∞) := Classical.choice (samples.{u} w K)
  have r (K) : AtRank w.ξ (s K).X :=
    (rank_at_limit lim (s K).recv).mpr ((s K).grade.symm ▸ (s K).generic)
  let q (K) : Classes (AtRank.{u} w.ξ) := ⟦⟨(s K).X,r K⟩⟧
  have bij : Function.Bijective q := by
    refine ⟨fun i j eq => ((s i).same (s j)).mp (Quotient.exact eq),?_⟩
    intro x
    obtain ⟨l,u,g⟩ := (rank_eq_cut_iff lim closed x.out.val.base).mp x.out.property
    let K := gradeBound w.ξ l
    refine ⟨K,?_⟩
    apply Eq.trans _ (Quotient.out_eq x)
    apply Quotient.sound
    exact potential_of_exact_empty (s K).recv.1 u.1 (s K).generic
      (show ExactAbove l ∅ (boundedClass w.ξ K) from g)
  let e := Equiv.ofBijective q bij
  let := e.symm.injective.countable
  let := Infinite.of_injective (fun i : ℕ => q ↑i) (fun _ _ h => ENat.natCast_inj.mp (bij.1 h))
  exact Cardinal.mk_eq_aleph0 _

end VCSimpler.Scott
