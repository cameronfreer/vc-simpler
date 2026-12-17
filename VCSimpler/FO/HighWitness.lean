module

public import VCSimpler.FO.GraphRankAgreement
import VCSimpler.FO.AuxiliaryAllSystemsUnused
import VCSimpler.FO.AuxiliaryGenericGraphs

/-! # Infinite systems and lower bounds at limit ranks

A model with an infinite system can be matched by one of strictly greater
height with the same unused count. At any limit up to the original height,
this agreement rules out stabilization below the limit.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language Ordinal Auxiliary
open scoped Classical ENat

/-- The decoded centers admit a cofinal marked path whose survivor system
is isomorphic to `s`. Centers outside the named sorts are allowed. -/
def RealizesSystem (M : NatModel graphTheory) (s : Unsigned.System ℕ) : Prop :=
  letI := T2.decode Auxiliary.lang M.graph
  -- Use the same equality instance as InfiniteSystemHeight on an arbitrary carrier.
  letI : DecidableEq {x // Owner M.graph x} := Classical.typeDecidableEq _
  ∃ (L : Auxiliary.Laws {x // Owner M.graph x}) (c : L.order.Cofinal)
    (p : ℕ → {x // Owner M.graph x}) (hp : MarkedPath p),
    Nonempty (Unsigned.System.Iso (Survival.system (l := L) c hp) s)

/-- Realize an arbitrary system with any prescribed number of unused centers. -/
theorem realize_system_nat (s : Unsigned.System ℕ) (k : ℕ∞) :
    ∃ M : NatModel graphTheory, RealizesSystem M s ∧ unusedCount M.graph = k := by
  obtain ⟨X, cnt, inst, L, c, p, hp, card, ⟨u⟩⟩ := realize_system_with_unused_count s k
  let := cnt
  let := inst
  have sat : X ⊨ Auxiliary.theory := (Auxiliary.model_iff X).mpr L
  let := Auxiliary.infinite X sat
  obtain ⟨G, pr, g⟩ := present_model Auxiliary.theory X sat
  obtain ⟨M, iso⟩ := graphTheory_on_nat G g
  let := T2.decode Auxiliary.lang G
  let := T2.decode Auxiliary.lang M.graph
  obtain ⟨a⟩ := present_iso pr
  obtain ⟨b⟩ := (graph_iso_iff G M.graph g M.satisfies).mp iso
  let f := b.comp a
  have K := (Auxiliary.model_iff _).mp (decode_model Auxiliary.theory M.graph M.satisfies).1
  let : DecidableEq {x // Owner M.graph x} := Classical.typeDecidableEq _
  have d := Survival.Transport.cofinal f (l := L.order) K.order c
  have hq := Survival.Transport.path f hp
  obtain ⟨v⟩ := Survival.Transport.system_isomorphic (L := L) (K := K) f c d hp hq
  refine ⟨M, ⟨K, d, _, hq, ⟨GenericGraphs.compose (GenericGraphs.inverse v) u⟩⟩, Eq.trans ?_ card⟩
  change (Exceptional.unused {x // Owner M.graph x}).encard = _
  apply Set.encard_congr
  apply f.symm.toEquiv.subtypeEquiv
  intro x
  exact forall_congr' fun s => not_congr (Survival.Transport.unary f.symm s.symbol x).symm

/-- A realization of a system on ℕ has infinitely many surviving points
and inherits the system's height. -/
theorem RealizesSystem.infinite {M : NatModel graphTheory} {s : Unsigned.System ℕ}
    (a : RealizesSystem M s) {α : Ordinal.{0}} (hs : s.IsHeight α) :
    InfiniteSystemAt M.graph α := by
  let := T2.decode Auxiliary.lang M.graph
  obtain ⟨L, c, p, hp, ⟨u⟩⟩ := a
  exact ⟨L, c, p, hp, Infinite.of_injective _ u.toEquiv.symm.injective, (u.isHeight_iff α).mp hs⟩

/-- Isomorphic graphs realize isomorphic systems, regardless of the chosen paths. -/
theorem RealizesSystem.iso {M N : NatModel graphTheory} {s t : Unsigned.System ℕ}
    (a : RealizesSystem M s) (b : RealizesSystem N t) (e : M.graph ≃g N.graph) :
    Nonempty (Unsigned.System.Iso s t) := by
  let := T2.decode Auxiliary.lang M.graph
  let := T2.decode Auxiliary.lang N.graph
  let : DecidableEq {x // Owner M.graph x} := Classical.typeDecidableEq _
  let : DecidableEq {x // Owner N.graph x} := Classical.typeDecidableEq _
  obtain ⟨L, c, p, hp, ⟨u⟩⟩ := a
  obtain ⟨K, d, q, hq, ⟨v⟩⟩ := b
  obtain ⟨f⟩ := (graph_iso_iff _ _ M.satisfies N.satisfies).mp ⟨e⟩
  obtain ⟨w⟩ := Survival.Transport.system_isomorphic (L := L) (K := K) f c d hp hq
  exact ⟨GenericGraphs.compose (GenericGraphs.inverse u) (GenericGraphs.compose w v)⟩

/-- With equal unused counts, an isomorphism of the realized systems lifts
to an isomorphism of the graphs. -/
theorem RealizesSystem.iso_of_system_iso {M N : NatModel graphTheory} {s t : Unsigned.System ℕ}
    (a : RealizesSystem M s) (b : RealizesSystem N t)
    (same : unusedCount M.graph = unusedCount N.graph) (e : Unsigned.System.Iso s t) :
    Nonempty (M.graph ≃g N.graph) := by
  let := T2.decode Auxiliary.lang M.graph
  let := T2.decode Auxiliary.lang N.graph
  obtain ⟨L, c, p, hp, ⟨u⟩⟩ := a
  obtain ⟨K, d, q, hq, ⟨v⟩⟩ := b
  apply (graph_iso_iff _ _ M.satisfies N.satisfies).mpr
  exact CutLift.Concrete.cutExtension.lifts L K c d hp hq same
    ⟨GenericGraphs.compose (GenericGraphs.compose u e) (GenericGraphs.inverse v)⟩

/-- The height of an infinite system and the number of unused centers
can be prescribed independently, including countably many unused centers. -/
theorem exists_infiniteSystemAt_unusedCount (δ : Ordinal.{0}) (small : δ < ω₁) (k : ℕ∞) :
    ∃ M : NatModel graphTheory, InfiniteSystemAt M.graph δ ∧ unusedCount M.graph = k := by
  obtain ⟨s, hs⟩ := Unsigned.System.LinearLabels.realizes_ordinal small
  obtain ⟨M, a, card⟩ := realize_system_nat s k
  exact ⟨M, a.infinite hs, card⟩

/-- Every nonzero limit up to the height of an infinite system bounds
the process rank from below. -/
theorem limit_le_processRank (M : NatModel graphTheory) {δ α : Ordinal.{0}}
    (lim : Order.IsSuccLimit δ) (sys : InfiniteSystemAt M.graph α) (le : δ ≤ α) :
    δ ≤ processRank M.graph := by
  by_contra! low
  have bound : processRank M.graph + ω ≤ δ := by
    apply (Ordinal.add_le_iff omega0_ne_zero).mpr
    intro β hβ
    obtain ⟨n, rfl⟩ := lt_omega0.mp hβ
    exact lim.add_natCast_lt low n
  have small := sys.graphHeight.countable
  obtain ⟨N, high, count⟩ := exists_infiniteSystemAt_unusedCount (α + 1)
    ((Cardinal.isSuccLimit_omega 1).add_one_lt small) (unusedCount M.graph)
  have agree := countingAndMatching.agree δ (le.trans_lt small) M N α (α + 1)
    sys high le (le.trans (lt_add_one α).le) count.symm
  have h : NatModel.Agree (processRank M.graph + ω) M.graph N.graph :=
    @TauCeti.BFEquiv.mono HubFormulas.lang _ ℕ ℕ (HubFormulas.model M.graph)
      (HubFormulas.model N.graph) 0 Fin.elim0 Fin.elim0 _ δ agree bound
  obtain ⟨e⟩ := iso_of_agree_add_omega le_rfl h
  exact (lt_add_one α).ne ((sys.graphHeight.map e M.satisfies N.satisfies).unique high.graphHeight)

/-- The same limit bound on an arbitrary countable vertex type. -/
theorem limit_le_processRank_of_countable {V : Type} [Countable V] {G : SimpleGraph V}
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) {δ α : Ordinal.{0}}
    (lim : Order.IsSuccLimit δ) (sys : InfiniteSystemAt G α) (le : δ ≤ α) :
    δ ≤ processRank G := by
  obtain ⟨M, ⟨e⟩⟩ := graphTheory_on_nat G sat
  let := HubFormulas.model G
  let := HubFormulas.model M.graph
  obtain ⟨f⟩ := (NatModel.model_equiv_iff G M.graph).mpr ⟨e⟩
  exact (limit_le_processRank M lim (sys.map e sat M.satisfies) le).trans
    f.selfStabilizationOrdinal_eq.ge

end VCSimpler.FO.TriangleGraph.Wide
