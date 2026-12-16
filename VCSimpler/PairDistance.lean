module

public import VCSimpler.PairMetric

/-! # Distances in the graph of closed pairs -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

private theorem pair_adj_preserved {m} {a b : Fin m → M}
    (h : SameAtomicType (L := chartLanguage) a b) (i j : Fin m) :
    (pairGraph M).Adj (a i) (a j) → (pairGraph M).Adj (b i) (b j) := by
  have transfer (i j : Fin m) :
      (∃ C : BaseChart 2, Names C ![a i, a j]) → ∃ C : BaseChart 2, Names C ![b i, b j] := by
    rintro ⟨C, named⟩
    have pair (s : Fin m → M) : s ∘ ![i, j] = ![s i, s j] := by
      funext k
      fin_cases k <;> rfl
    have rel := h.rel_iff C ![i, j]
    rw [pair a, pair b] at rel
    exact ⟨C, rel.mp named⟩
  rintro ⟨ne, named⟩
  exact ⟨mt (h.eq_iff i j).mpr ne, named.imp (transfer i j) (transfer j i)⟩

/-- Spending one move per edge transfers a walk to a distance bound. -/
private theorem dist_le_walk (G : SimpleGraph M)
    (adj : ∀ {n} {a b : Fin n → M}, SameAtomicType (L := chartLanguage) a b →
      ∀ i j, G.Adj (a i) (a j) → G.Adj (b i) (b j))
    {x z : M} (p : G.Walk x z) {m} {a b : Fin m → M}
    (e : BFEquiv (L := chartLanguage) (p.length : Ordinal.{0}) m a b)
    (i j : Fin m) (hi : a i = x) (hj : a j = z) :
    G.dist (b i) (b j) ≤ p.length := by
  induction p generalizing m with
  | nil =>
    have eq := ((BFEquiv.zero.mp (e.mono bot_le)).eq_iff i j).mp (hi.trans hj.symm)
    simp [eq]
  | @cons x y z h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at e
    obtain ⟨v, ev⟩ := ((BFEquiv.add_one _ _ _).mp e).2.1 y
    have step := adj (BFEquiv.zero.mp (ev.mono bot_le)) i.castSucc (Fin.last m)
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hi] at step
    have rest := ih ev (Fin.last m) j.castSucc (by simp) (by simpa using hj)
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at rest
    have tri := (step h).reachable.dist_triangle_left (b j)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (step h), add_comm] at tri
    exact tri.trans (Nat.succ_le_succ rest)

/-- At depth `ω`, matching tuples agree on all distances in the graph of closed pairs. -/
theorem pair_preserved (law : Lawful ξ l) {m} {a b : Fin m → M}
    (e : BFEquiv (L := chartLanguage) (ω : Ordinal.{0}) m a b) (i j : Fin m) :
    (pairGraph M).dist (a i) (a j) = (pairGraph M).dist (b i) (b j) := by
  have le {s t : Fin m → M} (h : BFEquiv (L := chartLanguage) (ω : Ordinal.{0}) m s t) :
      (pairGraph M).dist (t i) (t j) ≤ (pairGraph M).dist (s i) (s j) := by
    obtain ⟨p, hp⟩ := (pair_tree law).connected.exists_walk_length_eq_dist (s i) (s j)
    exact (dist_le_walk _ pair_adj_preserved p (h.mono (natCast_lt_omega0 p.length).le)
      i j rfl rfl).trans_eq hp
  exact le_antisymm (le e.symm) (le e)

end VCSimpler.Reading
