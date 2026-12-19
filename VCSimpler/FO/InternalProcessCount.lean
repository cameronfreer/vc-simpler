module

public import VCSimpler.FO.GraphInternalRank
public import VCSimpler.FO.PrimeInternalRank
public import VCSimpler.FO.GraphElementaryRank
public import VCSimpler.FO.OmegaProcesses
public import VCSimpler.FO.LimitAgreement

/-! # The first two internal Scott ranks of the graph theory

The prime graph represents the unique process of internal rank ω.
The other processes of process rank ω all have internal rank ω + 1.
Thus the first two multiplicities for internal rank are 1 and ℵ₀.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal Cardinal TauCeti

/-- Realized processes stratified by the supremum of the successors
of the individual tuple ranks. -/
def internalProcesses (δ : Ordinal.{0}) : Set Process :=
  {p | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    graphInternalRank G = δ ∧ graphProcess G = p}

theorem mem_internalProcesses_iff {V : Type} (G : SimpleGraph V)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory) {δ : Ordinal.{0}} :
    graphProcess G ∈ internalProcesses δ ↔ graphInternalRank G = δ := by
  refine ⟨?_, fun h => ⟨V,G,sat,h,rfl⟩⟩
  rintro ⟨W,H,_,r,e⟩
  exact (internalRank_eq_of_class ((graphProcess_eq_iff sat).mp e.symm)).trans r

theorem countable_internalProcesses (δ : Ordinal.{0}) (small : δ < ω₁) :
    (internalProcesses δ).Countable := by
  apply (countable_processes_through δ small).mono
  rintro p ⟨V,G,sat,r,e⟩
  exact ⟨V,G,sat,(processRank_le_internalRank G).trans_eq r,e⟩

/-- At a successor, remove exactly those processes of predecessor
process rank whose tuple ranks have no maximum. -/
theorem internalProcesses_succ (δ : Ordinal.{0}) :
    internalProcesses (δ + 1) = realizedProcesses {δ} \ internalProcesses δ := by
  ext p
  constructor
  · rintro ⟨V,G,sat,r,rfl⟩
    have eq : processRank G = δ := by
      refine le_antisymm ((internalRank_le_add_one_iff G δ).mp r.le) ?_
      by_contra! lt
      exact (lt_add_one δ).not_ge (r.ge.trans ((internalRank_le_processRank_add_one G).trans
        (Order.add_one_le_iff.mpr lt)))
    exact ⟨⟨V,G,sat,eq,rfl⟩, fun h => (lt_add_one δ).ne
      (((mem_internalProcesses_iff G sat).mp h).symm.trans r)⟩
  · rintro ⟨⟨V,G,sat,r,rfl⟩,miss⟩
    have eq := Set.mem_singleton_iff.mp r
    rw [mem_internalProcesses_iff G sat] at miss ⊢
    exact le_antisymm ((internalRank_le_add_one_iff G δ).mpr eq.le)
      (Order.add_one_le_iff.mpr (lt_of_le_of_ne
        (eq.ge.trans (processRank_le_internalRank G)) (Ne.symm miss)))

/-- In particular, two consecutive successor operations introduce
no ambiguity between the two rank conventions. -/
theorem internalProcesses_succ_succ (δ : Ordinal.{0}) :
    internalProcesses (δ + 1 + 1) = realizedProcesses {δ + 1} := by
  rw [internalProcesses_succ]
  ext p
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨V,G,sat,r,rfl⟩ := h
  rw [mem_internalProcesses_iff G sat, internalRank_of_successor
    (G := G) (δ := δ) (Set.mem_singleton_iff.mp r)]
  exact (lt_add_one _).ne'

/-- The realized countable internal ranks also number exactly ℵ₁. -/
theorem internal_rank_range_card :
    #{δ : Ordinal.{0} | δ < ω₁ ∧ (internalProcesses δ).Nonempty} = ℵ₁ := by
  let D := {δ : Ordinal.{0} | δ < ω₁ ∧ (internalProcesses δ).Nonempty}
  have bound : D ⊆ Set.Iio ω₁ := fun _ h => h.1
  apply le_antisymm
  · simpa using mk_le_mk_of_subset bound
  apply aleph_one_le_iff.mpr
  apply lt_of_not_ge
  intro le
  have small : D.Countable := le_aleph0_iff_set_countable.mp le
  have cover := small.biUnion fun δ h => countable_internalProcesses δ h.1
  have c : (realizedProcesses (Set.Iio ω₁)).Countable := by
    apply cover.mono
    rintro p ⟨V,G,sat,r,rfl⟩
    have lt := (internalRank_le_processRank_add_one G).trans_lt
      ((Cardinal.isSuccLimit_omega 1).add_one_lt r)
    have mem := (mem_internalProcesses_iff G sat).mpr rfl
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨lt,_,mem⟩, mem⟩
  exact aleph0_lt_aleph_one.not_ge (countable_rank_processes_card ▸
    le_aleph0_iff_set_countable.mpr c)

/-- Each tuple of the prime graph has a finite orbit witness. Agreement
at ω is therefore enough to identify its process among models of
internal rank ω, regardless of the cardinality of the model. -/
theorem internalProcesses_omega :
    ∃ M : NatModel Auxiliary.graphTheory, Auxiliary.PrimeModel.GraphCandidate M.graph ∧
      internalProcesses ω = {graphProcess M.graph} := by
  obtain ⟨M,p,_,emb⟩ := exists_prime_processRank_eq_omega.{0}
  have rank : graphInternalRank M.graph = ω := prime_internal_eq_omega M.graph p M.satisfies
  refine ⟨M,p,Set.eq_singleton_iff_unique_mem.mpr
    ⟨(mem_internalProcesses_iff M.graph M.satisfies).mpr rank,?_⟩⟩
  rintro _ ⟨V,G,sat,r,rfl⟩
  let := model M.graph
  let := model G
  obtain ⟨e⟩ := emb V sat
  have agree := graph_bf_omega (a := e ∘ (Fin.elim0 : Fin 0 → ℕ)) (b := Fin.elim0)
    (fun φ => e.map_formula φ Fin.elim0)
  rw [Subsingleton.elim (e ∘ (Fin.elim0 : Fin 0 → ℕ)) (Fin.elim0 : Fin 0 → V)] at agree
  exact (graphProcess_eq_iff sat).mpr ⟨sat, potentialIso_of_internal_le_limit
    isSuccLimit_omega0 r.le rank.le agree⟩

theorem count_internal_omega : #(internalProcesses ω) = 1 := by
  obtain ⟨_,_,h⟩ := internalProcesses_omega
  rw [h, mk_singleton]

theorem count_internal_omega_add_one : #(internalProcesses (ω + 1)) = ℵ₀ := by
  refine le_antisymm (le_aleph0_iff_set_countable.mpr (countable_internalProcesses _
    ((Cardinal.isSuccLimit_omega 1).add_one_lt omega0_lt_omega_one))) ?_
  rw [internalProcesses_succ, ← not_lt, lt_aleph0_iff_set_finite]
  have many : (realizedProcesses {ω}).Infinite := by
    rw [Set.Infinite, ← lt_aleph0_iff_set_finite, Auxiliary.PrimeModel.count_graph_processes_omega]
    exact lt_irrefl _
  obtain ⟨_,_,h⟩ := internalProcesses_omega
  rw [h]
  exact many.sdiff (Set.finite_singleton _)

end VCSimpler.FO.TriangleGraph.Wide
