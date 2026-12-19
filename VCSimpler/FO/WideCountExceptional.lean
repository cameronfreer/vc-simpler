module

public import VCSimpler.FO.WideCountTransfer
import VCSimpler.FO.GraphReflection

/-! # Exceptional processes on arbitrary carriers

Reflect past a common bound on the ranks of countable exceptional models.
An infinite survivor system in the reflection would transfer back, so the
reflected graph is exceptional too. Its rank bound upgrades agreement to
potential isomorphism.
-/

@[expose] public section

namespace VCSimpler.FO.WideCount

open FirstOrder FirstOrder.Language Ordinal TauCeti Auxiliary
open TriangleGraph TriangleGraph.Wide

/-- This includes both missing paths and finite survivor systems. -/
def exceptional : Set Process :=
  {P | ∃ (V : Type) (G : SimpleGraph V), (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
    (¬ ∃ α, InfiniteSystemAt G α) ∧ graphProcess G = P}

private noncomputable def smallExceptions : Set (NatModel.Types graphTheory) :=
  NatModel.isoClass '' {M : NatModel graphTheory | ¬ ∃ α, InfiniteSystemAt M.graph α}

/-- Every exceptional process has an exceptional realization on the naturals. -/
theorem exceptional_representative {V : Type} {G : SimpleGraph V}
    (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (miss : ¬ ∃ α, InfiniteSystemAt G α) :
    ∃ M : NatModel graphTheory, (¬ ∃ α, InfiniteSystemAt M.graph α) ∧
      graphProcess M.graph = graphProcess G := by
  let _ : Countable smallExceptions := countingAndMatching.exceptional.to_subtype
  let rank (q : smallExceptions) := processRank q.val.out.graph
  let δ := max testDepth (⨆ q, rank q)
  have small : δ < ω₁ := max_lt testDepth_lt
    (Ordinal.iSup_lt_omega_one fun q => processRank_lt_omega_one q.val.out.graph)
  have bound := isPrincipal_add_omega 1 small omega0_lt_omega_one
  let := HubFormulas.model G
  obtain ⟨U,b,_,_,_,satU,agree⟩ := graph_reflection G le_add_self bound
    (fun β h => countable_bfTupleSetoid G sat β (h.trans bound)) sat Fin.elim0
  let := HubFormulas.model (G.induce U)
  obtain ⟨M,iso⟩ := graphTheory_on_nat (G.induce U) satU
  let := HubFormulas.model M.graph
  obtain ⟨e⟩ := (NatModel.model_equiv_iff _ _).mpr iso
  have h := agree.trans (e.bfEquiv _ b)
  rw [Subsingleton.elim (e ∘ b) Fin.elim0] at h
  have exc : ¬ ∃ α, InfiniteSystemAt M.graph α := by
    rintro ⟨α,sys⟩
    exact miss (infinite_path_of_agree sat
      (h.symm.mono ((le_max_left _ _).trans le_self_add)) sys)
  let q : smallExceptions := ⟨M.isoClass,M,exc,rfl⟩
  have same := (process_eq_nat q.val.out M).mpr (Quotient.out_eq q.val)
  have low : processRank M.graph ≤ δ :=
    (congrArg Sigma.fst same).ge.trans ((Ordinal.le_iSup rank q).trans (le_max_right _ _))
  exact ⟨M,exc,(graphProcess_eq_iff M.satisfies).mpr
    ⟨M.satisfies,potentialIso_of_bfEquiv_add_omega low h.symm⟩⟩

/-- Countability of the exceptional processes needs no path classification. -/
theorem countable_exceptional : exceptional.Countable := by
  let _ : Countable smallExceptions := countingAndMatching.exceptional.to_subtype
  apply (Set.countable_range (fun q : smallExceptions => graphProcess q.val.out.graph)).mono
  rintro _ ⟨V,G,sat,miss,rfl⟩
  obtain ⟨M,exc,same⟩ := exceptional_representative sat miss
  exact ⟨⟨M.isoClass,M,exc,rfl⟩,
    ((process_eq_nat _ M).mpr (Quotient.out_eq M.isoClass)).trans same⟩

end VCSimpler.FO.WideCount
