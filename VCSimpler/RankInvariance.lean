module

public import VCSimpler.ScottClasses

/-! # Potential isomorphisms preserve both Scott ranks -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal

universe u

variable {M N : Type u} [chartLanguage.Structure M] [chartLanguage.Structure N]

private theorem match_tuple (h : PotentialIso (L := chartLanguage) M N) {n : ℕ} (xs : Fin n → M) :
    ∃ ys : Fin n → N, ∀ α : Ordinal.{u}, BFEquiv (L := chartLanguage) α n xs ys := by
  induction n with
  | zero =>
    rw [Subsingleton.elim xs Fin.elim0]
    exact ⟨Fin.elim0,potentialIso_iff_bfEquiv_all.mp h⟩
  | succ n ih =>
    obtain ⟨ys,hy⟩ := ih (Fin.init xs)
    obtain ⟨y,eq⟩ := BFEquiv.exists_forth_of_all hy (xs (Fin.last n))
    rw [Fin.snoc_init_self] at eq
    exact ⟨_,eq⟩

/-- Matched tuples stabilize at the same depth. Transfer a candidate tuple across,
apply stability there, and transfer agreement back. -/
theorem orbit_le_of_match (h : PotentialIso (L := chartLanguage) M N)
    {n : ℕ} {xs : Fin n → M} {ys : Fin n → N}
    (same : ∀ α : Ordinal.{u}, BFEquiv (L := chartLanguage) α n xs ys) :
    orbitRank (L := chartLanguage) xs ≤ orbitRank (L := chartLanguage) ys := by
  apply orbitRank_le
  rw [mem_orbitStable_iff]
  intro zs eq α
  obtain ⟨ws,other⟩ := match_tuple h zs
  have mid := ((same _).symm.trans eq).trans (other _)
  have all := (mem_orbitStable_iff ..).mp (orbitRank_mem_orbitStable (L := chartLanguage) ys) ws mid α
  exact ((same α).trans all).trans (other α).symm

private theorem ranks_le (h : PotentialIso (L := chartLanguage) M N) :
    processRank M ≤ processRank N ∧ internalRank M ≤ internalRank N := by
  constructor
  · rw [processRank_def]
    apply Ordinal.iSup_le
    intro p
    obtain ⟨ys,hy⟩ := match_tuple h p.2
    exact (orbit_le_of_match h hy).trans (orbitRank_le_selfStabilizationOrdinal ys)
  · rw [internalRank,internalScottRank_def]
    apply Ordinal.iSup_le
    intro p
    obtain ⟨ys,hy⟩ := match_tuple h p.2
    exact Order.add_one_le_iff.mpr
      ((orbit_le_of_match h hy).trans_lt (orbitRank_lt_internalScottRank ys))

theorem ranks_of_potential (h : PotentialIso (L := chartLanguage) M N) :
    processRank M = processRank N ∧ internalRank M = internalRank N :=
  ⟨le_antisymm (ranks_le h).1 (ranks_le h.symm).1,
    le_antisymm (ranks_le h).2 (ranks_le h.symm).2⟩

end VCSimpler.Scott
