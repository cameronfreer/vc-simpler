module

public import VCSimpler.FO.InitialCut
public import VCSimpler.FO.LevelOneRank
public import VCSimpler.FO.OrbitDeparture
public import VCSimpler.FO.HeightProcesses

/-! # Deletion rounds force lower bounds on tuple ranks

Varying the time within a single round changes the orbit, while keeping
the entire history before that round fixed. A permanent representative
can therefore witness every strict lower bound in the same orbit rank.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language Ordinal TauCeti Survival CutLift CutLift.Concrete
open Unsigned.System.LinearLabels
open scoped Classical

variable {M : Type} [lang.Structure M] [DecidableEq M] (A : Laws M)
    (c : A.order.Cofinal) {p : ℕ → M} [DecidableEq (Point A p)] (hp : MarkedPath p)
    {α β : Ordinal.{0}}

/-- Agreement up to the start of a round is enough for a lower bound at
that round, with the full initial depth retained. -/
theorem bf_of_record (height : (system (l := A) c hp).IsHeight α)
    (le : β ≤ α) {r t : Run p} {x y : M} (hx : r.edge 0 = {x}) (hy : t.edge 0 = {y})
    (eq : let s := system (l := A) c hp; Copy.marks s β (point A r) = Copy.marks s β (point A t)) :
    BFEquiv (L := lang) (ω + 1 + β) 1 ![x] ![y] := by
  obtain ⟨C, rel, marks⟩ := survivor_cut r t hx hy eq
  let h := strategy (continuation_exists A A c c hp hp (fixed A))
    (continuation_exists A A c c hp hp (fixed A).symm)
  have ready : Ready h β C.view := ⟨⟨C,rfl⟩,marks⟩
  refine ready.add_depth (Equiv.refl _) ?_ height height le le _ _ ?_
  · rintro _ ⟨D,rfl⟩
    exact fun _ _ pairs => D.initial_bf _ pairs
  · intro i
    fin_cases i
    exact .inl rel

variable [Countable M] [Infinite (Point A p)]

/-- No representative present at the start of β has stabilized by depth ω + 1 + β,
even if its own time at β is already known to be finite. -/
theorem present_gt (height : (system (l := A) c hp).IsHeight α)
    (lt : β < α) {r : Run p} {x : M} (hx : r.edge 0 = {x})
    (present : point A r ∈ (system (l := A) c hp).remaining β) :
    ω + 1 + β < orbitRank (L := lang) ![x] := by
  let s := system (l := A) c hp
  obtain ⟨y,z,t,u,hy,hz,ht,hu,sep⟩ := exists_departure_pair A c hp height lt
  have none : Copy.marks s β (point A r) = none :=
    (Copy.encode_none ..).mpr (s.remaining_iff_present.mp present)
  have hits (w : M) (v : Run p) (hw : v.edge 0 = {w}) (d : ℕ+)
      (label : s.label (point A v) = some (β,d)) :
      BFEquiv (L := lang) (ω + 1 + β) 1 ![x] ![w] := by
    apply bf_of_record A c hp height lt.le hx hw
    change Copy.marks s β (point A r) = Copy.encode β (s.label (point A v))
    simp [none, label, Copy.encode]
  by_contra! low
  have stable := (mem_orbitStable_iff_of_countable ..).mp ((orbitRank_le_iff ..).mp low)
  obtain ⟨e,eq⟩ := stable _ (hits y t hy 1 ht)
  obtain ⟨f,ef⟩ := stable _ (hits z u hz 2 hu)
  have ey : e x = y := congrFun eq 0
  have fz : f x = z := congrFun ef 0
  exact sep ⟨f.comp e.symm, by rw [← ey]; simp [fz]⟩

theorem process_bound (height : (system (l := A) c hp).IsHeight α)
    (pos : α ≠ 0) : ω + 1 + α ≤ selfStabilizationOrdinal (L := lang) M := by
  apply (Ordinal.add_le_iff pos).mpr
  intro β lt
  obtain ⟨x,r,hx,hr⟩ := exists_departure_run A c hp height lt 1
  refine (present_gt A c hp height lt hx ?_).trans_le (orbitRank_le_selfStabilizationOrdinal _)
  rw [Unsigned.System.remaining_iff_present,hr]
  exact le_rfl

/-- If any points survive the final round, one fixed representative supplies
the lower bound for every earlier round, including at limit heights. -/
theorem permanent_bound (height : (system (l := A) c hp).IsHeight α)
    (pos : α ≠ 0) (high : let s := system (l := A) c hp; 0 < s.K (s.remaining α)) :
    ω + 1 + α < internalScottRank (L := lang) M := by
  obtain ⟨x,r,hx,hr⟩ := exists_permanent_run A c hp height high
  refine lt_of_le_of_lt ?_ (orbitRank_lt_internalScottRank (L := lang) ![x])
  apply (Ordinal.add_le_iff pos).mpr
  intro β lt
  apply present_gt A c hp height lt hx
  rw [Unsigned.System.remaining_iff_present,hr]
  trivial

end VCSimpler.FO.Auxiliary.LevelOneOrbit

namespace VCSimpler.FO.TriangleGraph.Wide

open Ordinal Auxiliary Auxiliary.LevelOneOrbit TauCeti
open scoped Classical ENat

variable {V : Type} [Countable V] {G : SimpleGraph V}
  {α : Ordinal.{0}} {k : ℕ∞} {M : NatModel graphTheory}

/-- The first ω + 1 moves come from the marked path. The survivor system
contributes its full height, with no restriction to limit ordinals. -/
theorem height_le_processRank (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (sys : InfiniteSystemAt G α) : ω + 1 + α ≤ processRank G := by
  let := T2.decode Auxiliary.lang G
  let : DecidableEq {x // Owner G x} := Classical.typeDecidableEq _
  obtain ⟨A,c,p,hp,_,h⟩ := sys
  by_cases zero : α = 0
  · rw [zero,add_zero]
    exact Order.add_one_le_iff.mpr (omega_lt_path_processRank sat A c hp)
  exact (process_bound A c hp h zero).trans (decode_rank_le_processRank sat)

/-- A nonzero terminal grade supplies a fixed point present throughout,
hence the strict inequality also holds when α is a limit. -/
theorem TerminalGrade.lt_internalRank (term : TerminalGrade M α k) (pos : 0 < k) :
    ω + 1 + α < graphInternalRank M.graph := by
  by_cases zero : α = 0
  · have high := height_le_processRank M.satisfies term.infinite
    rw [zero,add_zero] at high ⊢
    by_contra! low
    exact (lt_add_one ω).not_ge (high.trans ((internalRank_le_add_one_iff _ _).mp low))
  obtain ⟨s,realized,h,rfl⟩ := term
  let := T2.decode Auxiliary.lang M.graph
  let : DecidableEq {x // Owner M.graph x} := Classical.typeDecidableEq _
  obtain ⟨A,c,p,hp,⟨e⟩⟩ := realized
  let : Infinite (Survival.Point A p) := Infinite.of_injective _ e.toEquiv.symm.injective
  have bound := permanent_bound A c hp ((e.isHeight_iff α).mp h) zero
    (pos.trans_eq (e.K_eq (e.remaining_iff α)))
  exact bound.trans_le (decode_internalRank_le_graphInternalRank M.satisfies)

end VCSimpler.FO.TriangleGraph.Wide
