module

public import VCSimpler.FO.GraphRankAgreement

/-! # Countable initial segments of the process rank spectrum

At any countable rank bound δ the isomorphism types are covered by
countably many representatives for agreement at δ + ω. Since there are
ℵ₁ isomorphism types in total, the realized ranks have cardinality ℵ₁.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Ordinal Cardinal

theorem processRank_lt_omega_one {V : Type*} [Countable V] (G : SimpleGraph V) :
    processRank G < ω₁ := by
  let := HubFormulas.model G
  exact TauCeti.selfStabilizationOrdinal_lt_omega_one (L := HubFormulas.lang) V

/-- Up to isomorphism only countably many models on ℕ have rank at most δ. -/
theorem countable_processRank_le (δ : Ordinal.{0}) (small : δ < ω₁) :
    (NatModel.isoClass '' {M : NatModel Auxiliary.graphTheory |
      processRank M.graph ≤ δ}).Countable := by
  obtain ⟨s, hs, cover⟩ := countable_agree_representatives (δ + ω)
    (Ordinal.isPrincipal_add_omega 1 small omega0_lt_omega_one)
  apply (hs.image NatModel.isoClass).mono
  rintro _ ⟨M, low, rfl⟩
  obtain ⟨N, hN, agree⟩ := cover M
  exact ⟨N, hN, ((NatModel.isoClass_eq M N).mpr (iso_of_agree_add_omega low agree)).symm⟩

/-- The same bound for any family of pairwise nonisomorphic countable
models, allowing different vertex types. -/
theorem countable_family_of_processRank_le (δ : Ordinal.{0}) (small : δ < ω₁)
    {ι : Type*} (V : ι → Type) [∀ i, Countable (V i)] (G : ∀ i, SimpleGraph (V i))
    (sat : ∀ i, letI := HubFormulas.model (G i); V i ⊨ Auxiliary.graphTheory)
    (low : ∀ i, processRank (G i) ≤ δ)
    (sep : ∀ i j, Nonempty (G i ≃g G j) → i = j) : Countable ι := by
  choose M hM using fun i => Auxiliary.graphTheory_on_nat (G i) (sat i)
  apply Set.countable_univ_iff.mp
  refine Set.MapsTo.countable_of_injOn (f := fun i => (M i).isoClass)
    ?_ ?_ (countable_processRank_le δ small)
  · intro i _
    let := HubFormulas.model (G i)
    let := HubFormulas.model (M i).graph
    obtain ⟨e⟩ := (NatModel.model_equiv_iff _ _).mpr (hM i)
    exact ⟨M i, e.selfStabilizationOrdinal_eq.ge.trans (low i), rfl⟩
  · intro i _ j _ h
    obtain ⟨a⟩ := hM i
    obtain ⟨b⟩ := hM j
    obtain ⟨e⟩ := (NatModel.isoClass_eq _ _).mp h
    exact sep i j ⟨(a.trans e).trans b.symm⟩

/-- Exactly ℵ₁ different process ranks occur among the countable models. -/
theorem processRank_range_card :
    #(Set.range fun M : NatModel Auxiliary.graphTheory => processRank M.graph) = ℵ₁ := by
  let R := Set.range fun M : NatModel Auxiliary.graphTheory => processRank M.graph
  have bound : R ⊆ Set.Iio (ω₁ : Ordinal.{0}) := by
    rintro _ ⟨M, rfl⟩
    exact processRank_lt_omega_one M.graph
  apply le_antisymm
  · simpa using mk_le_mk_of_subset bound
  · apply aleph_one_le_iff.mpr
    apply lt_of_not_ge
    intro le
    have small : R.Countable := le_aleph0_iff_set_countable.mp le
    have cover := small.biUnion fun δ hδ => countable_processRank_le δ (bound hδ)
    have c : Countable (NatModel.Types Auxiliary.graphTheory) := by
      apply Set.countable_univ_iff.mp
      apply cover.mono
      intro q _
      exact Set.mem_iUnion₂.mpr ⟨processRank q.out.graph, ⟨q.out, rfl⟩,
        q.out, le_refl (processRank q.out.graph), Quotient.out_eq q⟩
    exact aleph0_lt_aleph_one.not_ge (Auxiliary.graph_spectrum.1 ▸
      (mk_le_aleph0 (α := NatModel.Types Auxiliary.graphTheory)))

end VCSimpler.FO.TriangleGraph.Wide
