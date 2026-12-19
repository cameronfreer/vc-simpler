module

public import VCSimpler.LocalSwap
public import VCSimpler.FreshOrbit
public import VCSimpler.PairDistance
public import VCSimpler.InfiniteRanks

/-! # The spectrum of Scott processes by rank

Rank means the first stabilization of the one-point back-and-forth
relations on all finite tuples. Equivalently it is the supremum of
tuple ranks. We also count by the supremum of their successors.
-/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Reading Reading.Context UncountableModel Cardinal

universe u

/-- Distant pairs can be indistinguishable for any prescribed finite number
of moves. Agreement at depth ω would preserve their different distances. -/
theorem omega_le_process (X : Model.{u}) : ω ≤ processRank X.carrier := by
  obtain ⟨_,_,⟨_,r⟩,stop⟩ := X.base.last_any
  by_contra! small
  obtain ⟨k,eq⟩ := Ordinal.lt_omega0.mp small
  have st := (process_le (M := X.carrier) k).mp (by simpa using eq.le)
  obtain ⟨x,y,z,xy,xz,yz,diff,same⟩ := terminal_triple r stop ((k+2)*2^k)
  have conn := (pair_tree r.1).connected
  have matched := local_swap r.1 (pairGraph X.carrier).dist
    (fun _ _ => SimpleGraph.dist_comm) (fun _ => SimpleGraph.dist_self)
    (fun _ _ _ => conn.dist_triangle) (fun _ _ => conn.dist_eq_zero_iff.mp)
    (pair_dist r.1) (pair_preserved r.1) k
    (same.mono (add_le_add_right (natCast_lt_omega0 k).le _)) xy xz yz
  exact diff (pair_preserved r.1 (st.bfEquiv_of_bfEquiv matched) 0 1)

/-- Exactly countably many Scott processes at each infinite rank below
ω₂, and none anywhere else. The quotient is by potential isomorphism. -/
theorem process_rank_spectrum (δ : Ordinal.{0}) :
    #(Classes (AtRank.{u} δ)) = if ω ≤ δ ∧ δ < ω_ 2 then ℵ₀ else 0 := by
  split
  · rename_i h
    exact infinite_rank_count ⟨δ,omega0_pos.trans_le h.1,h.2⟩ h.1
  · rename_i h
    apply Cardinal.mk_eq_zero_iff.mpr
    refine ⟨fun q => h ?_⟩
    have eq : processRank q.out.val.carrier = Ordinal.lift.{u} δ := q.out.property
    exact ⟨Ordinal.lift_le.mp (by rw [lift_omega0, ← eq]; exact omega_le_process _),
      Ordinal.lift_lt.mp (eq.symm.trans_lt (process_lt_second q.out.val.base))⟩

/-- A finite terminal height forces all tuple ranks to be finite,
although there is no uniform finite bound. -/
theorem internal_of_finite_height {X : Model.{u}} {ξ : Ordinal.{0}} {l : X.carrier → Stamp}
    (r : Receiver ξ l) (term : ¬ Reaches X.carrier (Order.succ ξ)) (fin : ξ < ω) :
    AtInternal ω X := by
  have bound := terminal_internal_le r term
  rw [add_omega0 fin, lift_omega0] at bound
  unfold AtInternal
  rw [lift_omega0]
  exact le_antisymm bound
    ((omega_le_process X).trans selfStabilizationOrdinal_le_internalScottRank)

/-- Already at height one every finite grade bound gives a distinct process
of internal rank ω. -/
theorem internal_count_at_omega : #(Classes (AtInternal.{u} ω)) = ℵ₀ := by
  let w : Stage := ⟨1,zero_lt_one,one_lt_omega0.trans (omega0_lt_omega_one.trans
    (omega_lt_omega.mpr one_lt_two))⟩
  let s (i : ℕ) := Classical.choice (samples.{u} w ↑i)
  have rank (i) : AtInternal ω (s i).X := by
    apply internal_of_finite_height (s i).recv _ one_lt_omega0
    rintro ⟨_,v⟩
    have p := receiver_unique (receiver_project v (Order.le_succ _)) (s i).recv
    have h := successor_unbounded v (congrFun p)
    rw [(s i).grade] at h
    exact ENat.natCast_ne_top _ h
  let q (i : ℕ) : Classes (AtInternal.{u} ω) := ⟦⟨(s i).X,rank i⟩⟧
  have inj : Function.Injective q := fun i j eq =>
    ENat.natCast_inj.mp (((s i).same (s j)).mp (Quotient.exact eq))
  let := countable_at_internal.{u} ω
  let := Infinite.of_injective q inj
  exact Cardinal.mk_eq_aleph0 _

open Classical in
/-- With a successor added to each tuple rank, every limit strictly between
ω and ω₂ has a unique process. Rank ω and all infinite successors below
ω₂ have countably many processes each. -/
theorem internal_rank_spectrum (δ : Ordinal.{0}) :
    #(Classes (AtInternal.{u} δ)) =
      if ω ≤ δ ∧ δ < ω_ 2 then
        if ω < δ ∧ Order.IsSuccLimit δ then 1 else ℵ₀
      else 0 := by
  split
  · rename_i h
    rcases h.1.eq_or_lt with eq|big
    · subst δ
      simpa using internal_count_at_omega.{u}
    split
    · rename_i cut
      exact internal_count_at_large_limit ⟨δ,cut.2.pos,h.2⟩ cut.2 big
    · rename_i no
      rcases Ordinal.zero_or_succ_or_isSuccLimit δ with z | ⟨β,eq⟩ | lim
      · exact (omega0_pos.not_ge (h.1.trans_eq z)).elim
      · subst δ
        have inf : ω ≤ β := Order.lt_succ_iff.mp big
        exact internal_count_after_infinite
          ⟨β,omega0_pos.trans_le inf,(Order.lt_succ β).trans h.2⟩ inf
      · exact (no ⟨big,lim⟩).elim
  · rename_i h
    apply Cardinal.mk_eq_zero_iff.mpr
    refine ⟨fun q => h ?_⟩
    have eq : internalRank q.out.val.carrier = Ordinal.lift.{u} δ := q.out.property
    have lo : processRank q.out.val.carrier ≤ internalRank q.out.val.carrier :=
      selfStabilizationOrdinal_le_internalScottRank
    have hi : internalRank q.out.val.carrier ≤ processRank q.out.val.carrier + 1 :=
      internalScottRank_le_succ_selfStabilizationOrdinal
    exact ⟨Ordinal.lift_le.mp (by rw [lift_omega0, ← eq]; exact (omega_le_process _).trans lo),
      Ordinal.lift_lt.mp (eq.symm.trans_lt (hi.trans_lt
        ((Ordinal.isSuccLimit_lift.mpr (Cardinal.isSuccLimit_omega 2)).add_one_lt
          (process_lt_second q.out.val.base))))⟩

end VCSimpler.Scott
