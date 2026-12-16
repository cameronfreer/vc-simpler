module

public import VCSimpler.FO.AllGraphRanks
public import VCSimpler.FO.CountableRankSlice
public import VCSimpler.FO.RigidSpectrum

/-! # The graph processes of countable rank on arbitrary uncountable carriers

At each countable rank, the classes on a fixed uncountable carrier are in
bijection with the countable models of that rank up to isomorphism.
Each such class has maximally many rigid realizations on that carrier.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal Cardinal TauCeti

private theorem stabilization_le {L : Language} [L.IsRelational] {M N : Type}
    [L.Structure M] [L.Structure N] (h : PotentialIso (L := L) M N) :
    selfStabilizationOrdinal (L := L) M ≤ selfStabilizationOrdinal (L := L) N := by
  let δ := selfStabilizationOrdinal (L := L) N
  apply selfStabilizationOrdinal_le
  rw [selfStabilizesCompletely_def]
  intro n a b
  refine ⟨fun e => ?_, fun f => f.mono (le_self_add)⟩
  have lift (x : Fin n → M) : ∃ y : Fin n → N, BFEquiv (L := L) (δ+1) n x y := by
    obtain ⟨y, eq⟩ := (potentialIso_iff_bfEquiv_all.mp h (δ+1+n)).exists_bfEquiv_append n x
    exact ⟨y, by simpa only [Function.comp_def, Fin.append_right] using eq.comp (Fin.natAdd 0)⟩
  obtain ⟨x, hx⟩ := lift a
  obtain ⟨y, hy⟩ := lift b
  have mid := ((hx.mono le_self_add).symm.trans e).trans (hy.mono le_self_add)
  exact (hx.trans ((((selfStabilizesCompletely_def N δ).mp
    (selfStabilizesCompletely_selfStabilizationOrdinal N)) n x y).mp mid)).trans hy.symm

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem processRank_eq_of_class (h : GraphClass Auxiliary.graphTheory G H) :
    processRank H = processRank G := by
  let := model G
  let := model H
  exact le_antisymm (stabilization_le h.2) (stabilization_le h.2.symm)

theorem processRank_lt_iff (sat : letI := model G; V ⊨ Auxiliary.graphTheory) :
    processRank G < ω₁ ↔ ∃ M : NatModel Auxiliary.graphTheory,
      GraphClass Auxiliary.graphTheory M.graph G := by
  refine ⟨countable_representative_of_processRank_lt G sat, ?_⟩
  rintro ⟨M, h⟩
  exact (processRank_eq_of_class h).trans_lt (processRank_lt_omega_one M.graph)


private theorem class_of_common {A B : Type} {F : SimpleGraph A} {K : SimpleGraph B}
    (p : GraphClass Auxiliary.graphTheory F G) (q : GraphClass Auxiliary.graphTheory K H)
    (e : F ≃g K) : GraphClass Auxiliary.graphTheory G H := by
  let := model G
  let := model H
  let := model F
  let := model K
  obtain ⟨i⟩ := (NatModel.model_equiv_iff _ _).mpr ⟨e⟩
  exact ⟨q.1, (q.2.trans i.potentialIso.symm).trans p.2.symm⟩

variable (Y : Type) [Uncountable Y]

/-- Even if G was given on a larger carrier, at countable rank every
uncountable cardinal is large enough for a rigid realization. -/
theorem maximal_rigid_of_processRank_lt (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (low : processRank G < ω₁) :
    #(RigidTypes Auxiliary.graphTheory G Y) = 2 ^ #Y := by
  obtain ⟨M, h⟩ := countable_representative_of_processRank_lt G sat low
  have size : #(GraphTypes Auxiliary.graphTheory M.graph Y) = 2 ^ #Y :=
    Auxiliary.maximal_scott_class M.graph M.satisfies (mk_le_aleph0.trans aleph0_lt_mk.le)
  obtain ⟨q⟩ := mk_ne_zero_iff.mp (size.trans_ne (power_ne_zero _ two_ne_zero))
  let := model G
  let := model M.graph
  let := model q.out.val
  apply Auxiliary.maximal_rigid_of_represented
  exact ⟨Quotient.mk _ ⟨q.out.val, q.out.property.1, q.out.property.2.trans h.2.symm⟩⟩

/-- The countable rank bound counts classes even when the carriers vary
and have arbitrary cardinalities. -/
theorem countable_classes_of_rank_le (δ : Ordinal.{0}) (small : δ < ω₁)
    {ι : Type*} (X : ι → Type) (A : ∀ i, SimpleGraph (X i))
    (sat : ∀ i, letI := model (A i); X i ⊨ Auxiliary.graphTheory)
    (low : ∀ i, processRank (A i) ≤ δ)
    (sep : ∀ i j, GraphClass Auxiliary.graphTheory (A i) (A j) → i = j) : Countable ι := by
  choose M hM using fun i =>
    countable_representative_of_processRank_lt (A i) (sat i) ((low i).trans_lt small)
  refine countable_family_of_processRank_le δ small (fun _ => ℕ) (fun i => (M i).graph)
    (fun i => (M i).satisfies) (fun i => (processRank_eq_of_class (hM i)).symm.trans_le (low i)) ?_
  intro i j iso
  obtain ⟨e⟩ := iso
  exact sep i j (class_of_common (hM i) (hM j) e)

end VCSimpler.FO.TriangleGraph.Wide
