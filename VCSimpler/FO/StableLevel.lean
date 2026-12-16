module

public import VCSimpler.FO.GraphRankAgreement

/-! # Potential isomorphism at a common stabilizing level

Once both structures have stabilized, agreement on the realized tuple
types of every arity at that level suffices for potential isomorphism.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder TauCeti

variable {L : Language} [L.IsRelational] {M N : Type} [L.Structure M] [L.Structure N]
  {δ : Ordinal.{0}}

/-- Match the whole extended tuple, then use stabilization in the target
to move its initial segment to the prescribed tuple. -/
private theorem extend_at_stable_level (hN : selfStabilizationOrdinal (L := L) N ≤ δ)
    (cover : ∀ (n : ℕ) (a : Fin n → M), ∃ b : Fin n → N, BFEquiv (L := L) δ n a b)
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} (hab : BFEquiv (L := L) δ n a b) (x : M) :
    ∃ z : N, BFEquiv (L := L) δ (n + 1) (Fin.snoc a x) (Fin.snoc b z) := by
  obtain ⟨t, ht⟩ := cover (n + 1) (Fin.snoc a x)
  cases t using Fin.snocCases with
  | snoc c y =>
    have hac : BFEquiv (L := L) δ n a c := by
      simpa only [Fin.snoc_comp_castSucc] using ht.comp Fin.castSucc
    have stable := (selfStabilizationOrdinal_le_iff N).mp hN
    have hcb := stable.bfEquiv_of_bfEquiv (β := δ + 1) (hac.symm.trans hab)
    obtain ⟨z, hz⟩ := ((BFEquiv.add_one δ c b).mp hcb).2.1 y
    exact ⟨z, ht.trans hz⟩

/-- At a common stabilizing level, potential isomorphism is equivalent to
realizing the same back-and-forth types of finite tuples. -/
theorem potentialIso_iff_level_eq
    (hM : selfStabilizationOrdinal (L := L) M ≤ δ)
    (hN : selfStabilizationOrdinal (L := L) N ≤ δ) :
    PotentialIso (L := L) M N ↔
      (∀ (n : ℕ) (a : Fin n → M), ∃ b : Fin n → N, BFEquiv (L := L) δ n a b) ∧
      (∀ (n : ℕ) (b : Fin n → N), ∃ a : Fin n → M, BFEquiv (L := L) δ n b a) := by
  rw [potentialIso_iff_exists_isTupleBFSystem]
  constructor
  · rintro ⟨S, hS⟩
    constructor
    · intro n a
      obtain ⟨b, h⟩ := hS.exists_snd_mem a
      exact ⟨b, hS.bfEquiv δ h⟩
    · intro n b
      obtain ⟨a, h⟩ := hS.exists_fst_mem b
      exact ⟨a, (hS.bfEquiv δ h).symm⟩
  · rintro ⟨mn, nm⟩
    refine ⟨{p | BFEquiv (L := L) δ p.1 p.2.1 p.2.2}, ⟨?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨b, h⟩ := mn 0 Fin.elim0
      rwa [Subsingleton.elim b Fin.elim0] at h
    · intro n a b h
      exact BFEquiv.sameAtomicType h
    · intro n a b h x
      exact extend_at_stable_level hN mn h x
    · intro n a b h y
      obtain ⟨x, hx⟩ := extend_at_stable_level hM nm (BFEquiv.symm h) y
      exact ⟨x, hx.symm⟩

end VCSimpler.FO.TriangleGraph.Wide
