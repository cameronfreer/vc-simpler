module

public import VCSimpler.FO.ReadBound
public import VCSimpler.FO.WideRank
public import VCSimpler.FO.WideCountTransfer

/-! # Exact Scott ranks of path graphs of arbitrary size

The initial shift is ω + 1. A low terminal entry costs one more move.
The tuple ranks attain their supremum except at a limit with no points left.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Ordinal TauCeti Auxiliary Auxiliary.LabelRead Auxiliary.Survival
open Unsigned.System Unsigned.System.Terminal
open TriangleGraph.CutLift (Center)
open scoped Classical ENat TriangleGraph

attribute [local instance] decoded centerDec

variable {V : Type} {G : SimpleGraph V} {α : Ordinal.{0}}
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory)

include sat

/-- The zero-height case needs only the path in a countable representative.
At positive heights we use the graph witnesses directly. -/
theorem rank_lower_of_height (h : InfiniteSystemAt G α) :
    ω + 1 + α ≤ processRank G := by
  by_cases pos : α ≠ 0
  · exact rank_lower_of_positive_height sat h pos
  rw [not_ne_iff.mp pos,add_zero]
  apply Order.add_one_le_iff.mpr
  by_contra! le
  obtain ⟨M,same⟩ := (processRank_lt_iff sat).mp (le.trans_lt omega0_lt_omega_one)
  let := HubFormulas.model G
  let := HubFormulas.model M.graph
  obtain ⟨β,sys⟩ := WideCount.infinite_path_of_agree M.satisfies
    (potentialIso_iff_bfEquiv_all.mp same.2 _) h
  exact (lt_add_one ω).not_ge (le_self_add.trans ((height_le_processRank M.satisfies sys).trans
    ((processRank_eq_of_class same).ge.trans le)))

variable {A : Auxiliary.Laws (Center G)} {p : ℕ → Center G} {hp : MarkedPath p}
  {c : A.order.Cofinal}

/-- Both conventions computed from the canonical deletion labels, without
a countability or presentation hypothesis. -/
theorem ranks_of_system [inf : Infinite (Point A p)] (hs : (system (l := A) c hp).IsHeight α) :
    let s := system (l := A) c hp
    processRank G = (if LowAt s α then ω + 1 + α + 1 else ω + 1 + α) ∧
    graphInternalRank G = (if s.K (s.remaining α) = 0 ∧ Order.IsSuccLimit α
      then processRank G else processRank G + 1) := by
  let s := system (l := A) c hp
  have lowBound := rank_lower_of_height sat (α := α) ⟨A,c,p,hp,inf,hs⟩
  have eq : processRank G = (if LowAt s α then ω + 1 + α + 1 else ω + 1 + α) := by
    split
    · rename_i low
      exact le_antisymm (bound_last hs sat) (Order.add_one_le_iff.mpr (graph_low_gt sat hs low))
    · rename_i high
      exact le_antisymm (bound_no_low hs sat high) lowBound
  refine ⟨eq,?_⟩
  split
  · rename_i done
    exact le_antisymm ((bound_exhausted hs sat done.2
      ((LinearLabels.exhausted_iff _ _).mp done.1)).trans lowBound) (processRank_le_internalRank G)
  rename_i stay
  split at eq
  · exact (internalRank_of_successor eq).trans (congrArg (· + 1) eq.symm)
  rw [eq]
  rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β,rfl⟩ | lim
  · rw [add_zero] at eq ⊢
    exact internalRank_of_successor eq
  · rw [Order.succ_eq_add_one,← add_assoc] at eq ⊢
    exact internalRank_of_successor eq
  have high : 0 < s.K (s.remaining α) := pos_of_ne_zero fun zero => stay ⟨zero,lim⟩
  exact le_antisymm ((internalRank_le_add_one_iff _ _).mpr eq.le)
    (Order.add_one_le_iff.mpr (graph_permanent_gt sat hs lim.bot_lt.ne' high))

end VCSimpler.FO.TriangleGraph.Wide
