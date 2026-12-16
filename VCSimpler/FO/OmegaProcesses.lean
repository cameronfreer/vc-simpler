module

public import VCSimpler.FO.GraphProcesses
public import VCSimpler.FO.PrimeSummand
public import VCSimpler.FO.SummandHomogeneous
public import VCSimpler.FO.HomogeneousRank

/-! # Exactly countably many graph processes have the least rank

Varying the finite number of centers outside all named sorts preserves
homogeneity of the auxiliary structure. The resulting graphs have
process rank ω and are pairwise nonisomorphic.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language TriangleGraph.Wide Ordinal Cardinal
open TriangleGraph (NatModel Owner)

theorem Homogeneous.transport {M N : Type} [lang.Structure M] [lang.Structure N]
    (h : Homogeneous M) (e : M ≃[lang] N) : Homogeneous N := by
  intro ι _ x y same
  obtain ⟨a, ha⟩ := h ι (e.symm ∘ x) (e.symm ∘ y) (fun φ =>
    (e.symm.toElementaryEmbedding.map_formula φ x).trans
      ((same φ).trans (e.symm.toElementaryEmbedding.map_formula φ y).symm))
  refine ⟨e.comp (a.comp e.symm), fun i => ?_⟩
  simpa using congrArg e (ha i)

/-- Each finite unused count is realized at rank ω. -/
theorem omega_with_unused (k : ℕ) : ∃ M : NatModel graphTheory,
    processRank M.graph = ω ∧ unusedCount M.graph = k := by
  obtain ⟨I, c⟩ := exists_auxiliary
  obtain ⟨J,L,card,unused,e,he⟩ := add_unused (M := ℕ) c k
  have hom := homogeneous_summand c k L unused e he
  have sm : (ℕ ⊕ Fin k) ⊨ theory := (model_iff _).mpr L
  obtain ⟨G,pr,sat⟩ := TriangleGraph.present_model theory _ sm
  obtain ⟨M,iso⟩ := graphTheory_on_nat G sat
  let := TriangleGraph.T2.decode lang G
  let := TriangleGraph.T2.decode lang M.graph
  obtain ⟨a⟩ := present_iso pr
  obtain ⟨b⟩ := (graph_iso_iff G M.graph sat M.satisfies).mp iso
  let f := b.comp a
  refine ⟨M, rank_of_homogeneous M.graph M.satisfies (hom.transport f), ?_⟩
  refine Eq.trans ?_ card
  change (Exceptional.unused {x // Owner M.graph x}).encard = _
  apply Set.encard_congr
  apply f.symm.toEquiv.subtypeEquiv
  intro x
  exact forall_congr' fun s => not_congr (Survival.Transport.unary f.symm s.symbol x).symm

/-- The multiplicity at the first possible process rank is exactly ℵ₀. -/
theorem count_graph_processes_omega : #(realizedProcesses {ω}) = ℵ₀ := by
  rw [realizedProcesses_card _ (Set.singleton_subset_iff.mpr omega0_lt_omega_one)]
  suffices h : #(NatModel.isoClass '' {M : NatModel graphTheory | processRank M.graph ∈
      ({ω} : Set Ordinal.{0})}) = ℵ₀ by rw [h, Cardinal.lift_aleph0]
  apply le_antisymm
  · apply le_aleph0_iff_set_countable.mpr
    exact (countable_processRank_le ω omega0_lt_omega_one).mono
      (Set.image_mono fun _ h => (Set.mem_singleton_iff.mp h).le)
  · choose M r k using omega_with_unused
    rw [← Cardinal.mk_nat]
    refine mk_le_of_injective (f := fun i : ℕ => (⟨(M i).isoClass, M i, r i, rfl⟩ :
      NatModel.isoClass '' {N : NatModel graphTheory | processRank N.graph ∈
        ({ω} : Set Ordinal.{0})})) ?_
    intro i j eq
    obtain ⟨e⟩ := (NatModel.isoClass_eq (M i) (M j)).mp (congrArg Subtype.val eq)
    exact ENat.natCast_inj.mp ((k i).symm.trans ((unusedCount_eq e (M i).satisfies
      (M j).satisfies).trans (k j)))

end VCSimpler.FO.Auxiliary.PrimeModel
