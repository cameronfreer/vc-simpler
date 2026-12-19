module

public import VCSimpler.PairMetric

/-! # Separated points in the tree of closed pairs -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

/-- Fresh equivalent neighbors in `P` give three mutually distant points.
The first two are equivalent but have different distances to the third. -/
theorem escape_triple {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}}
    {l : M → Stamp} (law : Lawful ξ l) {P : M → Prop} (start : ∃ x, P x)
    (fresh : ∀ x, P x → ∀ S : Set M, S.Finite →
      ∃ y, y ∉ S ∧ (pairGraph M).Adj x y ∧ P y ∧
        BFEquiv (L := chartLanguage) (ω + ω : Ordinal.{0}) 1 (fun _ => x) (fun _ => y))
    (r : ℕ) :
    ∃ x y z : M, r < (pairGraph M).dist x y ∧ r < (pairGraph M).dist x z ∧
      r < (pairGraph M).dist y z ∧ (pairGraph M).dist x z ≠ (pairGraph M).dist y z ∧
      BFEquiv (L := chartLanguage) (ω + ω : Ordinal.{0}) 1 (fun _ => x) (fun _ => y) := by
  obtain ⟨z, hz⟩ := start
  have tree := pair_tree law
  have reach (n : ℕ) : ∃ x, P x ∧ (pairGraph M).dist x z = n ∧
      BFEquiv (L := chartLanguage) (ω + ω : Ordinal.{0}) 1 (fun _ => z) (fun _ => x) := by
    induction n with
    | zero => exact ⟨z, hz, SimpleGraph.dist_self, BFEquiv.refl _ _⟩
    | succ n ih =>
      obtain ⟨x, hx, dx, bzx⟩ := ih
      obtain ⟨p, hp, lp⟩ := tree.connected.exists_path_of_dist x z
      obtain ⟨y, out, adj, hy, bxy⟩ := fresh x hx _ p.support.finite_toSet
      refine ⟨y, hy, ?_, bzx.trans bxy⟩
      -- The fresh edge extends the path, which is still shortest by uniqueness.
      obtain ⟨q, hq, lq⟩ := tree.connected.exists_path_of_dist y z
      have eq : q = p.cons adj.symm := (tree.existsUnique_path y z).unique hq (hp.cons out)
      rw [← lq, eq, SimpleGraph.Walk.length_cons, lp, dx]
  obtain ⟨x, _, dx, bzx⟩ := reach (r + 1)
  obtain ⟨y, _, dy, bzy⟩ := reach (2 * (r + 1))
  have tri := tree.connected.dist_triangle (u := y) (v := x) (w := z)
  rw [SimpleGraph.dist_comm (u := y) (v := x)] at tri
  exact ⟨x, y, z, by omega, by omega, by omega, by omega, bzx.symm.trans bzy⟩

end VCSimpler.Reading
