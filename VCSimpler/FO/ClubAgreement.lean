module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import VCSimpler.FO.HighWitness
public import VCSimpler.FO.InternalProcessCount
public import VCSimpler.FO.UnusedAgreement
import VCSimpler.FO.GraphReflection

/-! # Agreement at a club of countable internal ranks

Below any countable deletion height, the exceptional and low presentations
together have bounded internal rank. At limits closed under these bounds,
a model on ℕ reaches the limit in either rank exactly when it has an
infinite system of at least that height.

Reflection at δ + ω transfers agreement to arbitrary carriers. At process
rank at least δ, equal unused counts imply agreement at δ. At internal
rank exactly δ, this determines the whole potential-isomorphism class.

For `h : δ ∈ internalAgreementClub`, use `h.1` for the limit property and
`graphClass_iff_at_internal_of_mem_club h` for classification.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

private noncomputable abbrev data := Auxiliary.countingAndMatching.data

/-- At these countable limits, high internal rank forces regularity and
at least the same lower bound on deletion height. -/
noncomputable def internalAgreementClub : Set (Set.Iio (ω₁ : Ordinal.{0})) :=
  let D := Auxiliary.countingAndMatching.data
  {δ | Order.IsSuccLimit δ.val ∧ ∀ M : NatModel Auxiliary.graphTheory,
    δ.val ≤ graphInternalRank M.graph → M ∈ D.regular ∧ δ.val ≤ D.height M}

/-- One bound covers all presentations in the low classes, including
the exceptional ones with finite systems. -/
private theorem rank_bound (α : Set.Iio (ω₁ : Ordinal.{0})) :
    ∃ β : Set.Iio (ω₁ : Ordinal.{0}), ∀ M : NatModel Auxiliary.graphTheory,
      β.val ≤ graphInternalRank M.graph → M ∈ data.regular ∧ α.val ≤ data.height M := by
  obtain ⟨β, small, bound⟩ := (data.countable_below α.val α.property).exists_lt_omega_one_forall_lt
    (r := fun q => graphInternalRank q.out.graph) (fun q _ => internalRank_lt_omega_one q.out.graph)
  refine ⟨⟨β, small⟩, fun M high => ?_⟩
  by_contra bad
  have low : M ∉ data.regular ∨ data.height M < α.val := by simpa using not_and_or.mp bad
  have lt := bound M.isoClass ⟨M, low, rfl⟩
  let N := M.isoClass.out
  obtain ⟨e⟩ := (NatModel.isoClass_eq N M).mp (Quotient.out_eq M.isoClass)
  have same : GraphClass Auxiliary.graphTheory M.graph N.graph :=
    ((graphProcess_eq_iff M.satisfies).mp rfl).of_iso e
  exact high.not_gt ((internalRank_eq_of_class same).symm.trans_lt lt)

/-- Closure under nonempty suprema in the countable ordinals. -/
theorem dirSupClosed_internalAgreementClub : DirSupClosed internalAgreementClub := by
  intro s sub ne _ δ lub
  obtain ⟨γ, hγ⟩ := ne
  have le : γ.val ≤ δ.val := lub.1 hγ
  constructor
  · rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨((sub hγ).1.pos.trans_le le).ne', fun α lt => ?_⟩
    obtain ⟨η, hη, a, b⟩ := lub.exists_between (b := ⟨α, lt.trans δ.property⟩) lt
    exact ((sub hη).1.succ_lt a).trans_le b
  · intro M high
    refine ⟨((sub hγ).2 M (le.trans high)).1, ?_⟩
    by_contra! lt
    obtain ⟨η, hη, a, b⟩ := lub.exists_between (b := ⟨data.height M, lt.trans δ.property⟩) lt
    exact (show data.height M < η.val from a).not_ge
      ((sub hη).2 M (le_trans b high)).2

/-- Take one step in a prescribed cofinal set, past both the rank bound
and all values of an additional function below the current ordinal. -/
private theorem next_bound {s : Set (Set.Iio (ω₁ : Ordinal.{0}))} (cof : IsCofinal s)
    (f : Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0})) (α : Set.Iio (ω₁ : Ordinal.{0})) :
    ∃ β ∈ s, α < β ∧ (∀ ξ < α, f ξ < β) ∧
      ∀ M : NatModel Auxiliary.graphTheory, β.val ≤ graphInternalRank M.graph →
        M ∈ data.regular ∧ α.val ≤ data.height M := by
  obtain ⟨ρ, bound⟩ := rank_bound α
  have c : (Set.Iio α).Countable :=
    (Cardinal.countable_Iio_of_lt_omega_one α.property).preimage Subtype.val_injective
  obtain ⟨γ, small, hf⟩ := c.exists_lt_omega_one_forall_lt
    (r := fun ξ => (f ξ).val) (fun ξ _ => (f ξ).property)
  let a : Set.Iio (ω₁ : Ordinal.{0}) :=
    ⟨α.val + 1, (Cardinal.isSuccLimit_omega 1).add_one_lt α.property⟩
  obtain ⟨β, mem, le⟩ := cof (max a (max ρ ⟨γ, small⟩))
  simp only [max_le_iff] at le
  obtain ⟨ha, hρ, hγ⟩ := le
  exact ⟨β, mem, lt_of_lt_of_le (show α < a from lt_add_one α.val) ha,
    fun ξ h => (hf ξ h).trans_le hγ, fun M high => bound M (le_trans hρ high)⟩

/-- Above any starting point, the agreement club meets any given club
at a point closed under any prescribed function on the countable ordinals.
The hypotheses on `s` are the two fields of Mathlib's `IsClub`. Use
`.univ .univ` for the whole interval and `id` for no extra closure condition. -/
theorem exists_mem_internalAgreementClub_inter {s : Set (Set.Iio (ω₁ : Ordinal.{0}))}
    (closed : DirSupClosed s) (cof : IsCofinal s)
    (f : Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0})) (α : Set.Iio (ω₁ : Ordinal.{0})) :
    ∃ δ ∈ internalAgreementClub ∩ s, α < δ ∧ ∀ ξ < δ, f ξ < δ := by
  choose step hstep using next_bound cof f
  obtain ⟨a, ha, start⟩ := cof α
  let u : ℕ → Set.Iio (ω₁ : Ordinal.{0}) := Nat.rec a (fun _ β => step β)
  let v (n : ℕ) := (u n).val
  let δ : Set.Iio (ω₁ : Ordinal.{0}) :=
    ⟨⨆ n, v n, Ordinal.iSup_lt_omega_one fun n => (u n).property⟩
  have le (n : ℕ) : u n ≤ δ := Ordinal.le_iSup v n
  have lt (n : ℕ) : u n < δ := (hstep (u n)).2.1.trans_le (le (n + 1))
  have mem : δ ∈ s := by
    refine closed (d := Set.range u) ?_ (Set.range_nonempty _) (.of_linearOrder _) ?_
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact ha
      | succ n => exact (hstep (u n)).1
    · exact ⟨Set.forall_mem_range.mpr le, fun {b} hb =>
        Ordinal.iSup_le fun n => hb (Set.mem_range_self n)⟩
  refine ⟨δ, ⟨⟨?_, ?_⟩, mem⟩, start.trans_lt (lt 0), ?_⟩
  · have lub : IsLUB (Set.range v) δ.val := isLUB_ciSup Ordinal.bddAbove_of_small
    apply lub.isSuccLimit_of_notMem (Set.range_nonempty _)
    rintro ⟨n, eq⟩
    exact (show v n < δ.val from lt n).ne eq
  · intro M high
    have good (n : ℕ) := (hstep (u n)).2.2.2 M (le_trans (le (n + 1)) high)
    exact ⟨(good 0).1, Ordinal.iSup_le fun n => (good n).2⟩
  · intro ξ hξ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (show ξ.val < ⨆ n, v n from hξ)
    exact ((hstep (u n)).2.2.1 ξ hn).trans_le (le (n + 1))

/-- The agreement limits are cofinal in the countable ordinals. -/
theorem isCofinal_internalAgreementClub : IsCofinal internalAgreementClub := by
  intro α
  obtain ⟨δ, mem, lt, _⟩ := exists_mem_internalAgreementClub_inter .univ .univ id α
  exact ⟨δ, mem.1, lt.le⟩

theorem isClub_internalAgreementClub : IsClub internalAgreementClub :=
  ⟨dirSupClosed_internalAgreementClub, isCofinal_internalAgreementClub⟩

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {δ : Set.Iio (ω₁ : Ordinal.{0})}

/-- The two rank conventions give the same lower bounds at every limit. -/
theorem limit_le_internalRank_iff_le_processRank {ξ : Ordinal.{0}} (lim : Order.IsSuccLimit ξ)
    (G : SimpleGraph V) : ξ ≤ graphInternalRank G ↔ ξ ≤ processRank G := by
  refine ⟨fun high => ?_, fun high => high.trans (processRank_le_internalRank G)⟩
  by_contra! low
  exact high.not_gt ((internalRank_le_processRank_add_one G).trans_lt (lim.add_one_lt low))

/-- At a club limit, reaching the limit in process rank is equivalent to
having an infinite system of at least that deletion height. -/
theorem le_processRank_iff_infiniteSystemAt_of_mem_club (mem : δ ∈ internalAgreementClub)
    (M : NatModel Auxiliary.graphTheory) :
    δ.val ≤ processRank M.graph ↔
      ∃ α, Auxiliary.InfiniteSystemAt M.graph α ∧ δ.val ≤ α := by
  constructor
  · classical
    intro high
    obtain ⟨reg, le⟩ := mem.2 M (high.trans (processRank_le_internalRank M.graph))
    change ∃ α, Auxiliary.InfiniteSystemAt M.graph α at reg
    change δ.val ≤ (if h : ∃ α, Auxiliary.InfiniteSystemAt M.graph α then h.choose else 0) at le
    rw [dite_eq_left reg] at le
    exact ⟨_, reg.choose_spec, le⟩
  · rintro ⟨α, sys, le⟩
    exact limit_le_processRank M mem.1 sys le

/-- The same height criterion holds for internal rank. -/
theorem le_internalRank_iff_infiniteSystemAt_of_mem_club (mem : δ ∈ internalAgreementClub)
    (M : NatModel Auxiliary.graphTheory) :
    δ.val ≤ graphInternalRank M.graph ↔
      ∃ α, Auxiliary.InfiniteSystemAt M.graph α ∧ δ.val ≤ α :=
  (limit_le_internalRank_iff_le_processRank mem.1 M.graph).trans
    (le_processRank_iff_infiniteSystemAt_of_mem_club mem M)

/-- Reflect at δ + ω so that the unused count is preserved, even at
δ = ω. A reflection of rank below δ would already be potentially
isomorphic to the original graph, contradicting its rank bound. -/
private theorem reflect_high (lim : Order.IsSuccLimit δ.val)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory) (high : δ.val ≤ processRank G) :
    ∃ M : NatModel Auxiliary.graphTheory, δ.val ≤ processRank M.graph ∧
      Auxiliary.unusedCount G = Auxiliary.unusedCount M.graph ∧
      @BFEquiv lang _ V ℕ (model G) (model M.graph) δ.val 0 Fin.elim0 Fin.elim0 := by
  have small := isPrincipal_add_omega 1 δ.property omega0_lt_omega_one
  let := model G
  obtain ⟨U, b, _, _, _, satU, agree⟩ := graph_reflection G le_add_self small
    (fun β lt => countable_bfTupleSetoid G sat β (lt.trans small)) sat Fin.elim0
  let := model (G.induce U)
  obtain ⟨M, iso⟩ := Auxiliary.graphTheory_on_nat (G.induce U) satU
  let := model M.graph
  obtain ⟨e⟩ := (NatModel.model_equiv_iff _ _).mpr iso
  have h := agree.trans (e.bfEquiv _ b)
  rw [Subsingleton.elim (e ∘ b) Fin.elim0] at h
  refine ⟨M, ?_, unusedCount_of_agree (G := G) (H := M.graph)
    (h.mono (add_le_add (omega0_le_of_isSuccLimit lim) le_rfl)), h.mono le_self_add⟩
  by_contra! low
  have same : GraphClass Auxiliary.graphTheory G M.graph :=
    ⟨M.satisfies, potentialIso_of_bfEquiv_add_omega low.le h.symm⟩
  exact high.not_gt ((processRank_eq_of_class same).symm.trans_lt low)

/-- At a club limit, models of process rank at least the limit agree
through that depth whenever their unused counts agree. -/
theorem high_agreement_of_mem_club (mem : δ ∈ internalAgreementClub)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (g : δ.val ≤ processRank G) (h : δ.val ≤ processRank H)
    (eq : Auxiliary.unusedCount G = Auxiliary.unusedCount H) :
    @BFEquiv lang _ V W (model G) (model H) δ.val 0 Fin.elim0 Fin.elim0 := by
  obtain ⟨M, m, e, x⟩ := reflect_high mem.1 sat g
  obtain ⟨N, n, f, y⟩ := reflect_high mem.1 sat' h
  obtain ⟨α, a, le⟩ := (le_processRank_iff_infiniteSystemAt_of_mem_club mem M).mp m
  obtain ⟨β, b, le'⟩ := (le_processRank_iff_infiniteSystemAt_of_mem_club mem N).mp n
  have agree := Auxiliary.countingAndMatching.agree δ.val δ.property M N α β a b le le'
    (e.symm.trans (eq.trans f))
  have mid := @BFEquiv.trans lang _ V ℕ ℕ (model G) (model M.graph) (model N.graph)
    0 _ _ _ δ.val x agree
  let := model G
  let := model H
  let := model N.graph
  exact mid.trans y.symm

/-- From ω + ω onwards, empty-tuple agreement at a club limit classifies
models of at least that process rank by their unused count. -/
theorem high_agreement_iff_of_mem_club (mem : δ ∈ internalAgreementClub)
    (large : ω + ω ≤ δ.val)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (g : δ.val ≤ processRank G) (h : δ.val ≤ processRank H) :
    @BFEquiv lang _ V W (model G) (model H) δ.val 0 Fin.elim0 Fin.elim0 ↔
      Auxiliary.unusedCount G = Auxiliary.unusedCount H := by
  let := model G
  let := model H
  exact ⟨fun agree => unusedCount_of_agree (agree.mono large),
    high_agreement_of_mem_club mem sat sat' g h⟩

/-- At an agreement limit, the unused count classifies the realized
processes of exactly that internal rank, on arbitrary carriers. -/
theorem process_eq_at_internal_of_mem_club (mem : δ ∈ internalAgreementClub)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (g : graphInternalRank G = δ.val) (h : graphInternalRank H = δ.val) :
    graphProcess G = graphProcess H ↔
      Auxiliary.unusedCount G = Auxiliary.unusedCount H := by
  let := model G
  let := model H
  rw [graphProcess_eq_iff sat]
  refine ⟨fun same => unusedCount_of_agree (potentialIso_iff_bfEquiv_all.mp same.2 _),
    fun eq => ⟨sat, potentialIso_of_internal_le_limit mem.1 g.le h.le ?_⟩⟩
  exact high_agreement_of_mem_club mem sat sat'
    ((limit_le_internalRank_iff_le_processRank mem.1 G).mp g.ge)
    ((limit_le_internalRank_iff_le_processRank mem.1 H).mp h.ge) eq

/-- Models of the same internal rank in the club belong to the same
potential-isomorphism class exactly when their unused counts agree. -/
theorem graphClass_iff_at_internal_of_mem_club (mem : δ ∈ internalAgreementClub)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (sat' : letI := model H; W ⊨ Auxiliary.graphTheory)
    (g : graphInternalRank G = δ.val) (h : graphInternalRank H = δ.val) :
    GraphClass Auxiliary.graphTheory G H ↔
      Auxiliary.unusedCount G = Auxiliary.unusedCount H := by
  rw [← graphProcess_eq_iff sat', eq_comm, process_eq_at_internal_of_mem_club mem sat sat' g h]

end VCSimpler.FO.TriangleGraph.Wide
