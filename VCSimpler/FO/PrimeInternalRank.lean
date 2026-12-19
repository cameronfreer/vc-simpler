module

public import VCSimpler.FO.PrimeRank
public import TauCeti.ModelTheory.Scott.Rank

/-! # The internal Scott rank of the prime graph

For a fixed tuple, the size of a finite witness for weak homogeneity
bounds its orbit rank. These bounds can vary with the tuple.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

/-- Matching the vertices of a finite witness takes at most one move per
vertex. The atomic type of the extended tuple then gives an induced embedding
whose restriction to the original tuple agrees with an automorphism. -/
theorem orbitRank_le_of_finite_witness {V : Type} {G : SimpleGraph V} {n : ℕ}
    (a : Fin n → V) {B : Set V} (fin : B.Finite) (sub : Set.range a ⊆ B)
    (extend : ∀ f : G.induce B ↪g G, ∃ σ : G ≃g G,
      ∀ z : Set.range a, σ z.val = f ⟨z.val, sub z.property⟩) :
    letI := model G
    orbitRank (L := lang) a ≤ Nat.card B := by
  let := model G
  apply orbitRank_le
  rw [mem_orbitStable_iff]
  intro b h β
  obtain ⟨σ, agree⟩ := automorphism_of_finite_witness fin sub extend le_rfl h
  exact bfEquiv_of_automorphism σ agree β

/-- A weakly homogeneous graph has finite orbit rank at each tuple. -/
theorem orbitRank_lt_omega_of_weaklyHomogeneous {V : Type} {G : SimpleGraph V}
    (weak : GraphAge.WeaklyHomogeneous G) {n : ℕ} (a : Fin n → V) :
    letI := model G
    orbitRank (L := lang) a < ω := by
  obtain ⟨B, fin, sub, extend⟩ := weak (Set.range a) (Set.finite_range a)
  exact (orbitRank_le_of_finite_witness a fin sub extend).trans_lt (natCast_lt_omega0 _)

/-- The prime graph attains internal Scott rank ω. -/
theorem prime_internal_eq_omega {V : Type} [Countable V] (G : SimpleGraph V)
    (p : Auxiliary.PrimeModel.GraphCandidate G)
    (sat : letI := HubFormulas.model G; V ⊨ Auxiliary.graphTheory) :
    letI := HubFormulas.model G
    internalScottRank (L := HubFormulas.lang) V = ω := by
  let := model G
  refine le_antisymm ?_ ((omega_le_processRank G sat).trans
    selfStabilizationOrdinal_le_internalScottRank)
  rw [internalScottRank_le_iff]
  exact fun _ a => orbitRank_lt_omega_of_weaklyHomogeneous (p.weak_limit sat).1 a

end VCSimpler.FO.TriangleGraph.Wide
