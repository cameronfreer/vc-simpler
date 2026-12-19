module

public import VCSimpler.FO.FaceUnionNext
public import VCSimpler.FO.FaceUnionOverlap

/-! # Inheriting generator cells and support conditions after completion -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset

variable {G J : Type} [DecidableEq G] [LinearOrder J] {s : Finset G}
    {round : G → J} {F : Finset G → Patch (Finset G × ℕ) J}

/-- Singleton faces supply the generator cells. Points and codes supported on a
proper face already occur on the boundary and restrict back to that face. -/
theorem Next.inherit_all (good : ∀ t ⊂ s, Good round t (F t))
    (sub : ∀ u ⊂ s, ∀ t ⊆ u, Below t (F t) (F u)) (large : 1 < s.card)
    {p : Patch (Finset G × ℕ) J} (h : Next s F p) :
    Good round s p ∧ ∀ t ⊂ s, Below t (F t) p := by
  have tags (x) (hx : x ∈ p.tags) : x.1 ⊆ s ∧ x.1.Nonempty := by
    rcases h.codes x hx with old | full
    · obtain ⟨u, hu, xu⟩ := mem_biUnion.mp old
      have us := mem_ssubsets.mp hu
      exact ⟨((good u us).codes x xu).trans us.1, (good u us).positive x xu⟩
    rw [full]
    exact ⟨Subset.refl _, card_pos.mp (Nat.zero_lt_of_lt large)⟩
  refine ⟨⟨h.size, ?_, fun x hx => (tags x hx).1, fun x hx => (tags x hx).2, h.dep, ?_⟩, ?_⟩
  · intro x hx
    rcases h.points x hx with old | full
    · obtain ⟨u, hu, xu⟩ := mem_biUnion.mp old
      have us := mem_ssubsets.mp hu
      exact ((good u us).points x xu).trans us.1
    exact full.subset
  · intro z hz
    have lt : ({z} : Finset G) ⊂ s := by
      refine ⟨singleton_subset_iff.mpr hz, fun rev => large.not_ge ?_⟩
      simpa only [card_singleton] using card_le_card rev
    have g := good {z} lt
    have inc := h.sub {z} lt
    obtain ⟨mark, u, hu, pred, cell⟩ := g.seeds z (mem_singleton_self z)
    obtain ⟨v, hv, _, cells, preds⟩ := inc.piece u hu
    have empty : (p.T.pred v).image p.code = ∅ := by rw [← preds, pred, image_empty]
    exact ⟨(inc.mark _ (g.seed_mem (mem_singleton_self z))).symm.trans mark,
      v, hv, image_eq_empty.mp empty, cells.symm.trans cell⟩
  · intro t ht
    refine ⟨h.sub t ht, ?_, ?_⟩
    · intro x hx small
      rcases h.points x hx with old | full
      · exact point_back good sub ht old small
      exact (ht.2 (full ▸ small : s ⊆ t)).elim
    · intro x hx small
      rcases h.codes x hx with old | full
      · exact code_back good sub ht old small
      exact (ht.2 (full ▸ small : s ⊆ t)).elim

end VCSimpler.FO.Unsigned.FaceBoundary
