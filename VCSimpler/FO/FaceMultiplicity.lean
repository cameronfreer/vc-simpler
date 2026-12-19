module

public import VCSimpler.FO.FaceGraph
public import VCSimpler.FO.FaceCarrier
public import VCSimpler.FO.WideMultiplicity
public import VCSimpler.FO.WideRankFormula
public import VCSimpler.FO.OrbitCounts
public import VCSimpler.FO.UnusedAgreement

/-! # Varying unused centers while keeping both Scott ranks fixed -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal TauCeti Auxiliary Auxiliary.Survival
open Unsigned.System Unsigned.System.Terminal
open TriangleGraph.CutLift (Center)
open scoped Classical ENat TriangleGraph

attribute [local instance] LabelRead.decoded LabelRead.centerDec

variable {V X : Type} [DecidableEq X]
  {s : Unsigned.System X} {G : SimpleGraph V} {α : Ordinal.{0}}

variable [Infinite X]

theorem RealizesOn.isHeight (r : RealizesOn G s) (hs : s.IsHeight α) :
    InfiniteSystemAt G α := by
  obtain ⟨A,c,p,hp,⟨e⟩⟩ := r
  exact ⟨A,c,p,hp,Infinite.of_injective _ e.toEquiv.symm.injective,(e.isHeight_iff α).mp hs⟩

theorem RealizesOn.ranks (r : RealizesOn G s)
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory) (hs : s.IsHeight α) :
    processRank G = (if LowAt s α then ω + 1 + α + 1 else ω + 1 + α) ∧
    graphInternalRank G = (if s.K (s.remaining α) = 0 ∧ Order.IsSuccLimit α
      then processRank G else processRank G + 1) := by
  obtain ⟨A,c,p,hp,⟨e⟩,ht,k,low⟩ := r.terminal hs
  let _ : Infinite (Point A p) := Infinite.of_injective _ e.toEquiv.symm.injective
  rw [← k,← low]
  exact ranks_of_system sat ht

private theorem unused_of_eq {W : Type} {H : SimpleGraph W}
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (eq : graphProcess G = graphProcess H) : unusedCount G = unusedCount H := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  exact unusedCount_of_agree (potentialIso_iff_bfEquiv_all.mp ((graphProcess_eq_iff sat).mp eq).2 _)

/-- The unused count is visible in the process even if nothing in
the labelled system changes. -/
theorem count_by_unused {U : Set Process} (count : U.Countable)
    (vary : ∀ n : ℕ, ∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
      unusedCount G = n ∧ graphProcess G ∈ U) : #U = ℵ₀ := by
  choose F sat size mem using vary
  let f (n : ℕ) : U := ⟨graphProcess (F n),mem n⟩
  let _ := count.to_subtype
  have : Infinite U := by
    apply Infinite.of_injective f
    intro i j h
    exact ENat.natCast_inj.mp ((size i).symm.trans
      ((unused_of_eq (sat i) (congrArg Subtype.val h)).trans (size j)))
  exact mk_eq_aleph0 _

/-- Processes on the specified vertex type with both ranks prescribed. -/
def jointOn (V : Type) (r s : Ordinal.{0}) : Set Process :=
  realizedProcessesOn V ∩ realizedProcesses {r} ∩ internalProcesses s

/-- On the original carrier there are exactly countably many processes
with this *pair* of ranks, as soon as we have an infinite survivor system. -/
theorem count_joint_on (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (h : InfiniteSystemAt G α) :
    #(jointOn V (processRank G) (graphInternalRank G)) = ℵ₀ := by
  unfold jointOn
  apply count_by_unused (V := V) ((countable_at_processRank _).mono
    (Set.inter_subset_left.trans Set.inter_subset_right))
  intro n
  obtain ⟨H,g,size,r,i⟩ := vary_unused_ranks sat h n
  exact ⟨H,g,size,⟨⟨H,g,rfl⟩,⟨V,H,g,r,rfl⟩⟩,(mem_internalProcesses_iff H g).mpr i⟩

def atRankOn (V : Type) (ξ : Ordinal.{0}) : Set Process :=
  realizedProcessesOn V ∩ realizedProcesses {ξ}

def atInternalOn (V : Type) (ξ : Ordinal.{0}) : Set Process :=
  realizedProcessesOn V ∩ internalProcesses ξ

/-- Every realized process rank has multiplicity ℵ₀, even on its witness carrier. -/
theorem count_atRankOn (sat : letI := HubFormulas.model G; V ⊨ graphTheory) :
    #(atRankOn V (processRank G)) = ℵ₀ := by
  by_cases h : ∃ ξ, InfiniteSystemAt G ξ
  · obtain ⟨ξ,h⟩ := h
    apply le_antisymm
    · exact (mk_le_mk_of_subset Set.inter_subset_right).trans (count_processes_le _)
    exact (count_joint_on sat h).ge.trans (mk_le_mk_of_subset Set.inter_subset_left)
  have := (graph_partition G sat).centers
  let _ : Infinite V := Infinite.of_injective (Subtype.val : {x // Owner G x} → V)
    Subtype.val_injective
  have small := (ranks_lt_omega_one_of_exceptional sat h).1
  rw [atRankOn,countable_rank_eq_on V small]
  rcases (omega_le_processRank G sat).eq_or_lt with e|gt
  · rw [← e]; exact PrimeModel.count_graph_processes_omega
  exact count_processes_above_omega gt small

/-- At internal rank ω there is one process. Every larger realized
internal rank has multiplicity ℵ₀ on its witness carrier. -/
theorem count_atInternalOn (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (high : ω < graphInternalRank G) :
    #(atInternalOn V (graphInternalRank G)) = ℵ₀ := by
  by_cases h : ∃ ξ, InfiniteSystemAt G ξ
  · obtain ⟨ξ,h⟩ := h
    apply le_antisymm
    · exact (mk_le_mk_of_subset Set.inter_subset_right).trans (count_internal_le _)
    exact (count_joint_on sat h).ge.trans (mk_le_mk_of_subset
      (fun _ h => ⟨h.1.1,h.2⟩))
  have := (graph_partition G sat).centers
  let _ : Infinite V := Infinite.of_injective (Subtype.val : {x // Owner G x} → V)
    Subtype.val_injective
  have small := (ranks_lt_omega_one_of_exceptional sat h).2
  rw [atInternalOn,countable_internal_eq_on V small]
  exact count_internal_above_omega high small

theorem count_processes_of_realized (h : (realizedProcesses {α}).Nonempty) :
    #(realizedProcesses {α}) = ℵ₀ := by
  obtain ⟨_,V,H,g,eq,_⟩ := h
  rw [← Set.mem_singleton_iff.mp eq]
  exact le_antisymm (count_processes_le _)
    ((count_atRankOn g).ge.trans (mk_le_mk_of_subset Set.inter_subset_right))

theorem count_internal_of_realized (high : ω < α) (h : (internalProcesses α).Nonempty) :
    #(internalProcesses α) = ℵ₀ := by
  obtain ⟨_,V,H,g,rfl,_⟩ := h
  exact le_antisymm (count_internal_le _)
    ((count_atInternalOn g high).ge.trans (mk_le_mk_of_subset Set.inter_subset_right))

/-- The number at a specified height is also sharp on every carrier
where that height is realized with an infinite system. -/
theorem count_at_height_on (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (h : InfiniteSystemAt G α) :
    Cardinal.mk ↥(realizedProcessesOn V ∩ WideCount.fibre α) = ℵ₀ := by
  apply count_by_unused (V := V) ((WideCount.countable_at_height α).mono Set.inter_subset_right)
  intro n
  obtain ⟨A,c,p,hp,inf,hs⟩ := h
  let _ : Infinite (Point A p) := inf
  obtain ⟨H,g,k,u⟩ := vary_unused sat (A := A) c hp n
  exact ⟨H,g,k,⟨H,g,rfl⟩,V,H,g,u.isHeight hs,rfl⟩

end VCSimpler.FO.TriangleGraph.Wide
