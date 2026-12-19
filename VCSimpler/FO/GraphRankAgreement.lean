module

public import VCSimpler.FO.GraphRank
public import VCSimpler.FO.AuxiliarySpectrum
public import TauCeti.ModelTheory.BackAndForth.AllLevels

/-! # Countable representatives for back-and-forth agreement

At depth δ + ω, agreement with a graph of process rank at most δ
determines its isomorphism type among countable graphs.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Ordinal TauCeti

open HubFormulas TauCeti.RelationalConfiguration in
/-- A countable family meeting every class of empty-tuple agreement at δ. -/
theorem countable_agree_representatives (δ : Ordinal.{0}) (small : δ < ω₁) :
    ∃ s : Set (NatModel Auxiliary.graphTheory), s.Countable ∧
      ∀ M : NatModel Auxiliary.graphTheory, ∃ N ∈ s, NatModel.Agree δ M.graph N.graph := by
  let C := Set.range (NatModel.code (T := Auxiliary.graphTheory))
  let B := (bfEquivSetoid lang ℕ δ).comap (Subtype.val : C → _)
  have : Countable (Quotient B) := Auxiliary.countingAndMatching.data.countable_level δ small
  choose rep code using fun q : Quotient B => Set.mem_range.mp q.out.property
  refine ⟨Set.range rep, Set.countable_range _, fun M => ?_⟩
  let q := Quotient.mk B ⟨M.code, Set.mem_range_self M⟩
  refine ⟨rep q, Set.mem_range_self q, (NatModel.bf_code_iff δ M (rep q)).mp ?_⟩
  rw [code q]
  have h := Quotient.exact (Quotient.out_eq q).symm
  exact h

universe u

/-- Stabilization in the first structure suffices. At the limit δ + ω,
TauCeti upgrades every match by one step, then propagates to all ordinals. -/
theorem potentialIso_of_bfEquiv_add_omega {L : FirstOrder.Language} [L.IsRelational]
    {M N : Type u} [L.Structure M] [L.Structure N] {δ : Ordinal.{u}}
    (low : selfStabilizationOrdinal (L := L) M ≤ δ)
    (agree : BFEquiv (L := L) (δ + ω) 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) :
    PotentialIso (L := L) M N := by
  have stable := (selfStabilizationOrdinal_le_iff M).mp low
  apply potentialIso_iff_bfEquiv_all.mpr
  intro β
  rcases le_total β (δ + ω) with h | h
  · exact agree.mono h
  · exact bfEquiv_of_le_of_forall_add_one (fun _ _ _ =>
      stable.bfEquiv_add_one_of_isSuccLimit (isSuccLimit_add δ isSuccLimit_omega0)
        (lt_add_of_pos_right δ omega0_pos)) h agree

open HubFormulas in
theorem iso_of_agree_add_omega {G H : SimpleGraph ℕ} {δ : Ordinal.{0}}
    (low : processRank G ≤ δ) (agree : NatModel.Agree (δ + ω) G H) :
    Nonempty (G ≃g H) :=
  (NatModel.model_equiv_iff G H).mp
    ((@countable_potentialIso_iff_iso lang ℕ ℕ (model G) (model H) _ _).mp
      (@potentialIso_of_bfEquiv_add_omega lang _ ℕ ℕ (model G) (model H) δ low agree))

end VCSimpler.FO.TriangleGraph.Wide
