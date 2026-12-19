module

public import VCSimpler.FO.StableLevel
public import TauCeti.ModelTheory.Scott.Rank

/-! # Agreement at a limit of internal ranks

A tuple whose orbit has already stabilized below a limit can be
matched at that limit. The same witness works at all earlier depths.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Ordinal TauCeti

variable {L : Language} [L.IsRelational] {M N : Type} [L.Structure M] [L.Structure N]
  {δ : Ordinal.{0}}

private theorem match_below_limit (lim : Order.IsSuccLimit δ)
    (h : BFEquiv (L := L) δ 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N))
    {β : Ordinal.{0}} (lt : β < δ) {n : ℕ} (a : Fin n → M) :
    ∃ b : Fin n → N, BFEquiv (L := L) β n a b := by
  obtain ⟨b, h⟩ := (h.mono (lim.add_natCast_lt lt n).le).exists_bfEquiv_append n a
  exact ⟨b, by simpa only [Function.comp_def, Fin.append_right] using h.comp (Fin.natAdd 0)⟩

private theorem match_at_limit (lim : Order.IsSuccLimit δ)
    (low : internalScottRank (L := L) M ≤ δ)
    (h : BFEquiv (L := L) δ 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N))
    (n : ℕ) (a : Fin n → M) :
    ∃ b : Fin n → N, BFEquiv (L := L) δ n a b := by
  have lt := (internalScottRank_le_iff M δ).mp low n a
  obtain ⟨b, e⟩ := match_below_limit lim h lt a
  refine ⟨b,(BFEquiv.limit lim a b).mpr ?_⟩
  intro β small
  obtain ⟨c, f⟩ := match_below_limit lim h.symm (max_lt lt small) b
  have same := e.trans (f.mono (le_max_left _ _))
  have ac := (mem_orbitStable_iff _ _).mp (orbitRank_mem_orbitStable a) c same β
  exact ac.trans (f.mono (le_max_right _ _)).symm

/-- At any limit bounding both internal Scott ranks, empty-tuple
agreement determines the entire Scott class. -/
theorem potentialIso_of_internal_le_limit (lim : Order.IsSuccLimit δ)
    (low : internalScottRank (L := L) M ≤ δ) (low' : internalScottRank (L := L) N ≤ δ)
    (h : BFEquiv (L := L) δ 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) :
    PotentialIso (L := L) M N :=
  (potentialIso_iff_level_eq (selfStabilizationOrdinal_le_internalScottRank.trans low)
    (selfStabilizationOrdinal_le_internalScottRank.trans low')).mpr
      ⟨match_at_limit lim low h, match_at_limit lim low' h.symm⟩

end VCSimpler.FO.TriangleGraph.Wide
