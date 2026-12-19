module

public import VCSimpler.FO.GraphRank
public import VCSimpler.FO.AuxiliaryWeakLimit
import VCSimpler.FO.AuxiliaryPrimeEmbeddingGraph

/-! # The prime graph attains the least possible process rank

A finite witness for weak homogeneity can be matched in finitely many moves.
At depth ω this places every pair of matching tuples in a single orbit.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

variable {V : Type} {G : SimpleGraph V}

/-- At any depth at least the size of the witness, match all its vertices.
The atomic type of the extended tuple gives an induced embedding and identifies
the original entries, including repetitions. -/
theorem automorphism_of_finite_witness {n : ℕ} {a b : Fin n → V}
    {B : Set V} (fin : B.Finite) (sub : Set.range a ⊆ B)
    (extend : ∀ f : G.induce B ↪g G, ∃ σ : G ≃g G,
      ∀ z : Set.range a, σ z.val = f ⟨z.val, sub z.property⟩)
    {δ : Ordinal.{0}} (le : Nat.card B ≤ δ)
    (h : letI := model G; BFEquiv (L := lang) δ n a b) :
    ∃ σ : G ≃g G, ∀ i, σ (a i) = b i := by
  let := model G
  let _ := fin.to_subtype
  let t := Finite.equivFin B
  let x := Subtype.val ∘ t.symm
  have depth : (0 : Ordinal.{0}) + Nat.card B ≤ δ := (zero_add _).trans_le le
  obtain ⟨y, hy⟩ := (h.mono depth).exists_bfEquiv_append _ x
  have atom := BFEquiv.zero.mp hy
  let j (z : B) := Fin.natAdd n (t z)
  have atIndex (z : B) : Fin.append a x (j z) = z.val :=
    (Fin.append_right a x (t z)).trans (congrArg Subtype.val (t.symm_apply_apply z))
  let f (z : B) := Fin.append b y (j z)
  have inj : Function.Injective f := by
    intro z w eq
    have same := (atom.eq_iff (j z) (j w)).mpr eq
    rw [atIndex, atIndex] at same
    exact Subtype.ext same
  have edges (z w : B) : G.Adj (f z) (f w) ↔ (G.induce B).Adj z w := by
    have same : G.Adj (Fin.append a x (j z)) (Fin.append a x (j w)) ↔ G.Adj (f z) (f w) :=
      atom.rel_iff HubFormulas.adj ![j z, j w]
    rw [atIndex, atIndex] at same
    exact same.symm
  obtain ⟨σ, agree⟩ := extend ⟨⟨f, inj⟩, fun {z w} => edges z w⟩
  refine ⟨σ, fun i => (agree ⟨a i, Set.mem_range_self i⟩).trans ?_⟩
  let z : B := ⟨a i, sub (Set.mem_range_self i)⟩
  have same := atom.eq_iff (j z) (Fin.castAdd (Nat.card B) i)
  rw [atIndex, Fin.append_left, Fin.append_left] at same
  exact same.mp rfl

/-- Match the whole witness for the range of the tuple. Atomic equalities
identify the named entries even when the tuple has repetitions. -/
theorem automorphism_of_bfEquiv_omega (weak : GraphAge.WeaklyHomogeneous G)
    {n : ℕ} {a b : Fin n → V}
    (h : letI := model G; BFEquiv (L := lang) (ω : Ordinal.{0}) n a b) :
    ∃ σ : G ≃g G, ∀ i, σ (a i) = b i := by
  obtain ⟨B, fin, sub, extend⟩ := weak (Set.range a) (Set.finite_range a)
  exact automorphism_of_finite_witness fin sub extend (natCast_lt_omega0 _).le h

/-- An automorphism of the graph witnesses back-and-forth agreement at every depth. -/
theorem bfEquiv_of_automorphism {n : ℕ} {a b : Fin n → V} (σ : G ≃g G)
    (agree : ∀ i, σ (a i) = b i) (β : Ordinal.{0}) :
    letI := model G
    BFEquiv (L := lang) β n a b := by
  let := model G
  let e : V ≃[lang] V := {
    toEquiv := σ.toEquiv
    map_fun' := fun {_} f => nomatch f
    map_rel' := by
      intro k R v
      cases R
      exact σ.map_rel_iff }
  rw [← show e ∘ a = b from funext agree]
  exact e.bfEquiv β a

/-- Weak homogeneity bounds simultaneous stabilization at every tuple length. -/
theorem processRank_le_omega_of_weaklyHomogeneous (weak : GraphAge.WeaklyHomogeneous G) :
    processRank G ≤ ω := by
  let := model G
  apply selfStabilizationOrdinal_le (L := lang) V
  rw [selfStabilizesCompletely_def]
  intro n a b
  refine ⟨fun h => ?_, fun h => h.mono le_self_add⟩
  obtain ⟨σ, agree⟩ := automorphism_of_bfEquiv_omega weak h
  exact bfEquiv_of_automorphism σ agree _

/-- Every countable presentation of the prime candidate has process rank ω. -/
theorem prime_processRank_eq_omega [Countable V] (prime : Auxiliary.PrimeModel.GraphCandidate G)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory) : processRank G = ω :=
  le_antisymm (processRank_le_omega_of_weaklyHomogeneous (prime.weak_limit sat).1)
    (omega_le_processRank G sat)

universe u

/-- The rank ω witness on ℕ embeds elementarily into every model of the theory. -/
theorem exists_prime_processRank_eq_omega :
    ∃ M : NatModel Auxiliary.graphTheory, Auxiliary.PrimeModel.GraphCandidate M.graph ∧
      processRank M.graph = ω ∧
      letI := model M.graph
      ∀ (Y : Type u) [lang.Structure Y], Y ⊨ Auxiliary.graphTheory → Nonempty (ℕ ↪ₑ[lang] Y) := by
  obtain ⟨M, prime, emb⟩ := Auxiliary.PrimeModel.exists_prime.{u}
  exact ⟨M, prime, prime_processRank_eq_omega prime M.satisfies, emb⟩

/-- The lower bound for the process rank spectrum is attained. -/
theorem omega_mem_processRank_range :
    ω ∈ Set.range (fun M : NatModel Auxiliary.graphTheory => processRank M.graph) := by
  obtain ⟨M, _, rank, _⟩ := exists_prime_processRank_eq_omega.{0}
  exact ⟨M, rank⟩

end VCSimpler.FO.TriangleGraph.Wide
