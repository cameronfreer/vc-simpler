module

public import VCSimpler.FO.ReadBound
public import VCSimpler.FO.EqualTerminalGraphCountable

/-! # Exact graph ranks from deletion data

The shift is ω + 1. A low terminal entry costs one further move.
The supremum of the tuple ranks is attained except at exhaustion
at a nonzero limit height.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Ordinal Auxiliary Auxiliary.LabelRead
open Unsigned.System Unsigned.System.Terminal
open scoped Classical ENat

variable {M : NatModel graphTheory} {α : Ordinal.{0}} {k : ℕ∞}

/-- A low point and a point attaining the terminal grade witness the extra move. -/
theorem TerminalGrade.ranks_of_low (term : TerminalGrade M α k) (low : TerminalLow M) :
    processRank M.graph = ω + 1 + α + 1 ∧ graphInternalRank M.graph = ω + 1 + α + 1 + 1 := by
  suffices eq : processRank M.graph = ω + 1 + α + 1 from ⟨eq,internalRank_of_successor eq⟩
  obtain ⟨s,a,h,rfl⟩ := term
  have l := (a.terminalLow_iff h).mp low
  let := T2.decode Auxiliary.lang M.graph
  let : DecidableEq {x // Owner M.graph x} := Classical.typeDecidableEq _
  obtain ⟨A,c,p,hp,⟨e⟩⟩ := a
  let : Infinite (Survival.Point A p) := Infinite.of_injective _ e.toEquiv.symm.injective
  have hs := (e.isHeight_iff α).mp h
  have le := ((iso_iff_grade_low hs h).mp ⟨e⟩).2.mpr l
  exact le_antisymm (bound_last hs M.satisfies) (Order.add_one_le_iff.mpr
    ((LevelOneOrbit.low_lt_rank A c hp hs le).trans_le (decode_rank_le_processRank M.satisfies)))

theorem TerminalGrade.processRank_of_no_low (term : TerminalGrade M α k)
    (high : ¬ TerminalLow M) : processRank M.graph = ω + 1 + α := by
  refine le_antisymm ?_ (height_le_processRank M.satisfies term.infinite)
  obtain ⟨s,a,h,rfl⟩ := term
  have l := mt (a.terminalLow_iff h).mpr high
  let := T2.decode Auxiliary.lang M.graph
  let : DecidableEq {x // Owner M.graph x} := Classical.typeDecidableEq _
  obtain ⟨A,c,p,hp,⟨e⟩⟩ := a
  let : Infinite (Survival.Point A p) := Infinite.of_injective _ e.toEquiv.symm.injective
  have hs := (e.isHeight_iff α).mp h
  exact bound_no_low hs M.satisfies (mt ((iso_iff_grade_low hs h).mp ⟨e⟩).2.mp l)

theorem TerminalGrade.ranks_top (term : TerminalGrade M α ⊤) :
    processRank M.graph = ω + 1 + α ∧ graphInternalRank M.graph = ω + 1 + α + 1 := by
  have high : ¬ TerminalLow M := by
    obtain ⟨s,a,h,grade⟩ := term
    exact fun low => h.finite_of_low ((a.terminalLow_iff h).mp low) grade
  have eq := term.processRank_of_no_low high
  exact ⟨eq,le_antisymm ((internalRank_le_add_one_iff _ _).mpr eq.le)
    (Order.add_one_le_iff.mpr (term.lt_internalRank (by simp)))⟩

theorem TerminalGrade.ranks_zero_limit (term : TerminalGrade M α 0)
    (lim : Order.IsSuccLimit α) :
    processRank M.graph = ω + 1 + α ∧ graphInternalRank M.graph = ω + 1 + α := by
  have lower := height_le_processRank M.satisfies term.infinite
  have mid := processRank_le_internalRank M.graph
  suffices upper : graphInternalRank M.graph ≤ ω + 1 + α from
    ⟨le_antisymm (mid.trans upper) lower,le_antisymm upper (lower.trans mid)⟩
  obtain ⟨s,a,h,grade⟩ := term
  let := T2.decode Auxiliary.lang M.graph
  let : DecidableEq {x // Owner M.graph x} := Classical.typeDecidableEq _
  obtain ⟨A,c,p,hp,⟨e⟩⟩ := a
  let : Infinite (Survival.Point A p) := Infinite.of_injective _ e.toEquiv.symm.injective
  exact bound_exhausted ((e.isHeight_iff α).mp h) M.satisfies lim
    ((LinearLabels.exhausted_iff _ _).mp ((e.K_eq (e.remaining_iff α)).symm.trans grade))

/-- Both rank conventions for a presentation on the natural numbers. -/
theorem TerminalGrade.ranks (term : TerminalGrade M α k) :
    processRank M.graph = (if TerminalLow M then ω + 1 + α + 1 else ω + 1 + α) ∧
    graphInternalRank M.graph = (if k = 0 ∧ Order.IsSuccLimit α then processRank M.graph
      else processRank M.graph + 1) := by
  by_cases stop : k = 0 ∧ Order.IsSuccLimit α
  · obtain ⟨rfl,lim⟩ := stop
    obtain ⟨r,i⟩ := term.ranks_zero_limit lim
    have high : ¬ TerminalLow M := fun low => (lt_add_one _).ne (r.symm.trans (term.ranks_of_low low).1)
    simp [high,r,i,lim]
  rw [ite_eq_right stop]
  by_cases low : TerminalLow M
  · obtain ⟨r,i⟩ := term.ranks_of_low low
    simp [low,r,i]
  rw [ite_eq_right low,term.processRank_of_no_low low]
  refine ⟨rfl,?_⟩
  have eq := term.processRank_of_no_low low
  by_cases zero : k = 0
  · rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β,rfl⟩ | lim
    · rw [add_zero] at eq ⊢
      exact internalRank_of_successor eq
    · rw [Order.succ_eq_add_one,← add_assoc] at eq ⊢
      exact internalRank_of_successor eq
    exact (stop ⟨zero,lim⟩).elim
  exact le_antisymm ((internalRank_le_add_one_iff _ _).mpr eq.le)
    (Order.add_one_le_iff.mpr (term.lt_internalRank (pos_of_ne_zero zero)))

/-- The formula does not depend on the enumeration of the countable graph. -/
theorem RealizesTerminalData.ranks {V : Type} {G : SimpleGraph V} {low : Prop}
    (g : letI := HubFormulas.model G; V ⊨ graphTheory) (a : RealizesTerminalData G α k low) :
    processRank G = (if low then ω + 1 + α + 1 else ω + 1 + α) ∧
    graphInternalRank G = (if k = 0 ∧ Order.IsSuccLimit α then processRank G
      else processRank G + 1) := by
  obtain ⟨M,iso,term,h⟩ := a
  let := HubFormulas.model G
  let := HubFormulas.model M.graph
  obtain ⟨e⟩ := (NatModel.model_equiv_iff _ _).mpr iso
  have c : GraphClass graphTheory M.graph G := ⟨g,e.potentialIso⟩
  rw [processRank_eq_of_class c, internalRank_eq_of_class c, ← h]
  exact term.ranks

end VCSimpler.FO.TriangleGraph.Wide
