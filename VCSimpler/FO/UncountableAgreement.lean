module

public import VCSimpler.FO.InternalProcessCount
import VCSimpler.FO.GraphReflection
public import VCSimpler.FO.UnusedAgreement

/-! # At the first uncountable internal rank

At every countable depth a graph whose rank is uncountable agrees with a
countable model of arbitrarily high deletion height. The matching model can
have the same unused count. High-rank graphs with the same count agree
at ω₁, which suffices for potential isomorphism if both internal ranks are ω₁.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti
open scoped ENat

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private noncomputable abbrev data := Auxiliary.countingAndMatching.data

private theorem rank_iso (iso : Nonempty (G ≃g H)) : processRank G = processRank H := by
  let := model G
  let := model H
  obtain ⟨e⟩ := (NatModel.model_equiv_iff _ _).mpr iso
  exact e.selfStabilizationOrdinal_eq

private def Matches (G : SimpleGraph V) (δ : Ordinal.{0})
    (M : NatModel Auxiliary.graphTheory) :=
  @BFEquiv lang _ V ℕ (model G) (model M.graph) δ 0 Fin.elim0 Fin.elim0

/-- Reflect at a depth past all ranks in the countable exceptional and
low part. A low reflection would already be a countable representative. -/
private theorem high_match (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (high : ω₁ ≤ processRank G) (δ : Ordinal.{0}) (small : δ < ω₁) :
    ∃ M : NatModel Auxiliary.graphTheory,
      M ∈ data.regular ∧ δ ≤ data.height M ∧ Matches G δ M := by
  let S := NatModel.isoClass '' {M | M ∉ data.regular ∨ data.height M < δ}
  have : Countable S := (data.countable_below δ small).to_subtype
  let rank (q : S) := processRank q.val.out.graph
  let γ := max δ (⨆ q, rank q)
  have bound : γ < ω₁ := max_lt small
    (Ordinal.iSup_lt_omega_one fun q => processRank_lt_omega_one q.val.out.graph)
  have lt := isPrincipal_add_omega 1 bound omega0_lt_omega_one
  let := model G
  obtain ⟨U,b,_,_,_,satU,agree⟩ := graph_reflection G le_add_self lt
    (fun β h => countable_bfTupleSetoid G sat β (h.trans lt)) sat Fin.elim0
  let := model (G.induce U)
  obtain ⟨M,iso⟩ := Auxiliary.graphTheory_on_nat (G.induce U) satU
  let := model M.graph
  obtain ⟨e⟩ := (NatModel.model_equiv_iff _ _).mpr iso
  have h := agree.trans (e.bfEquiv _ b)
  rw [Subsingleton.elim (e ∘ b) Fin.elim0] at h
  suffices ok : M ∈ data.regular ∧ δ ≤ data.height M from
    ⟨M,ok.1,ok.2,h.mono ((le_max_left _ _).trans le_self_add)⟩
  by_contra bad
  have low : M ∉ data.regular ∨ data.height M < δ := by simpa using not_and_or.mp bad
  let q : S := ⟨M.isoClass,M,low,rfl⟩
  have le : processRank M.graph ≤ γ := by
    have iso := (NatModel.isoClass_eq q.val.out M).mp (Quotient.out_eq q.val)
    exact (rank_iso iso).ge.trans ((Ordinal.le_iSup rank q).trans (le_max_right _ _))
  have p : GraphClass Auxiliary.graphTheory G M.graph :=
    ⟨M.satisfies,potentialIso_of_bfEquiv_add_omega le h.symm⟩
  exact high.not_gt ((processRank_eq_of_class p).symm.trans_lt (processRank_lt_omega_one _))



private theorem match_with_count (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (high : ω₁ ≤ processRank G) (δ : Ordinal.{0}) (small : δ < ω₁) :
    ∃ M : NatModel Auxiliary.graphTheory, M ∈ data.regular ∧ δ ≤ data.height M ∧
      data.unused M = Auxiliary.unusedCount G ∧ Matches G δ M := by
  have bound := isPrincipal_add_omega 1 omega0_lt_omega_one omega0_lt_omega_one
  obtain ⟨M,r,h,m⟩ := high_match sat high _ (max_lt small bound)
  let := model G
  let := model M.graph
  unfold Matches at m
  exact ⟨M,r,(le_max_left _ _).trans h,
    (unusedCount_of_agree (G := G) (H := M.graph) (m.mono (le_max_right _ _))).symm,
    m.mono (le_max_left _ _)⟩

/-- All graph models of uncountable process rank agree through every
countable depth exactly when their numbers of unused centers agree,
counting all infinite sizes alike. -/
theorem high_agreement_iff (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (g : ω₁ ≤ processRank G) (h : ω₁ ≤ processRank H) :
    @BFEquiv lang _ V W (model G) (model H) (ω₁ : Ordinal.{0}) 0 Fin.elim0 Fin.elim0 ↔
      Auxiliary.unusedCount G = Auxiliary.unusedCount H := by
  let := model G
  let := model H
  constructor
  · intro m
    exact unusedCount_of_agree (m.mono
      (isPrincipal_add_omega 1 omega0_lt_omega_one omega0_lt_omega_one).le)
  intro eq
  apply (BFEquiv.limit (Cardinal.isSuccLimit_omega 1) _ _).mpr
  intro δ small
  obtain ⟨M,r,a,e,x⟩ := match_with_count sat g δ small
  obtain ⟨N,s,b,f,y⟩ := match_with_count sat' h δ small
  have agree := data.agree δ small M r N s a b (e.trans (eq.trans f.symm))
  have mid := @BFEquiv.trans lang _ V ℕ ℕ (model G) (model M.graph) (model N.graph)
    0 _ _ _ δ x agree
  let := model N.graph
  exact mid.trans (BFEquiv.symm y)

/-- Agreement at all countable depths either identifies the whole process,
or both graphs have uncountable process rank and the same unused count. -/
theorem agreement_omega_one_iff (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory) :
    @BFEquiv lang _ V W (model G) (model H) (ω₁ : Ordinal.{0}) 0 Fin.elim0 Fin.elim0 ↔
      graphProcess G = graphProcess H ∨ (ω₁ ≤ processRank G ∧ ω₁ ≤ processRank H ∧
        Auxiliary.unusedCount G = Auxiliary.unusedCount H) := by
  let := model G
  let := model H
  rw [graphProcess_eq_iff sat]
  constructor
  · intro m
    rcases lt_or_ge (processRank G) ω₁ with g|g
    · exact .inl ⟨sat,potentialIso_of_bfEquiv_add_omega (δ := processRank G) le_rfl
        (m.mono (isPrincipal_add_omega 1 g omega0_lt_omega_one).le)⟩
    rcases lt_or_ge (processRank H) ω₁ with h|h
    · exact .inl ⟨sat,(potentialIso_of_bfEquiv_add_omega (δ := processRank H) le_rfl
        (m.symm.mono (isPrincipal_add_omega 1 h omega0_lt_omega_one).le)).symm⟩
    exact .inr ⟨g,h,(high_agreement_iff sat sat' g h).mp m⟩
  · rintro (p|⟨g,h,e⟩)
    · exact potentialIso_iff_bfEquiv_all.mp p.2 _
    · exact (high_agreement_iff sat sat' g h).mpr e

private theorem high_of_internal (rank : graphInternalRank G = ω₁) : ω₁ ≤ processRank G := by
  by_contra! lt
  exact ((internalRank_le_processRank_add_one G).trans_lt
    ((Cardinal.isSuccLimit_omega 1).add_one_lt lt)).ne rank

/-- At internal rank ω₁ the unused count is a complete invariant
of the realized Scott process. -/
theorem process_eq_at_internal_omega_one (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (g : graphInternalRank G = ω₁) (h : graphInternalRank H = ω₁) :
    graphProcess G = graphProcess H ↔
      Auxiliary.unusedCount G = Auxiliary.unusedCount H := by
  let := model G
  let := model H
  rw [graphProcess_eq_iff sat, ← high_agreement_iff sat sat'
    (high_of_internal g) (high_of_internal h)]
  exact ⟨fun p => potentialIso_iff_bfEquiv_all.mp p.2 _,
    fun m => ⟨sat,potentialIso_of_internal_le_limit (Cardinal.isSuccLimit_omega 1) g.le h.le m⟩⟩

/-- At most countably many realized graph processes have internal rank ω₁,
allowing arbitrary model cardinalities. -/
theorem countable_internalProcesses_omega_one :
    (internalProcesses ω₁).Countable := by
  choose X A sat rank eq using fun p : internalProcesses ω₁ => p.property
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := fun p => Auxiliary.unusedCount (A p))
  intro p q same
  have e := (process_eq_at_internal_omega_one (sat p) (sat q) (rank p) (rank q)).mpr same
  exact Subtype.ext ((eq p).symm.trans (e.trans (eq q)))

end VCSimpler.FO.TriangleGraph.Wide
