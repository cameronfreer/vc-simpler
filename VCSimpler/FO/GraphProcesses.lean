module

public import VCSimpler.FO.GraphProcessCount
public import VCSimpler.FO.GraphLevels
public import VCSimpler.FO.StableLevel

/-! # Counting the realized Scott processes of the graph theory

A process records the realized injective tuple types, in every finite
arity, through the first level of simultaneous stabilization.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal Cardinal TauCeti

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def graphThrough (G : SimpleGraph V) (δ : Ordinal.{0}) :=
  fun i : Set.Iic δ => graphLevel G i.val

theorem graphThrough_eq_iff {δ : Ordinal.{0}} (g : processRank G ≤ δ)
    (h : processRank H ≤ δ) :
    graphThrough G δ = graphThrough H δ ↔
      @PotentialIso lang V W (model G) (model H) := by
  let := model G
  let := model H
  rw [potentialIso_iff_level_eq (L := lang) (δ := δ) g h, ← graphLevel_subset_iff G H,
    ← graphLevel_subset_iff H G]
  constructor
  · intro eq
    have top : graphLevel G δ = graphLevel H δ := congrFun eq ⟨δ, Set.mem_Iic.mpr le_rfl⟩
    rw [top]
    exact ⟨fun _ => Set.Subset.rfl, fun _ => Set.Subset.rfl⟩
  · rintro ⟨l,r⟩
    funext i n
    exact (graphProjection_image i.property G n).symm.trans <|
      (congrArg (Set.image (graphProjection i.property))
        (Set.Subset.antisymm (l n) (r n))).trans (graphProjection_image i.property H n)

abbrev Process := Σ δ : Ordinal.{0}, ∀ i : Set.Iic δ, ∀ n, Set (GraphTupleType i.val n)

noncomputable def graphProcess (G : SimpleGraph V) : Process :=
  ⟨processRank G, graphThrough G (processRank G)⟩

theorem graphProcess_eq_iff (sat : letI := model G; V ⊨ Auxiliary.graphTheory) :
    graphProcess G = graphProcess H ↔ GraphClass Auxiliary.graphTheory H G := by
  have aux {δ ε} (g : processRank G = δ) (h : processRank H = ε) :
      (⟨δ, graphThrough G δ⟩ : Process) = ⟨ε, graphThrough H ε⟩ ↔
        GraphClass Auxiliary.graphTheory H G := by
    by_cases eq : δ = ε
    · cases eq
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      rw [graphThrough_eq_iff g.le h.le]
      exact ⟨fun p => ⟨sat,p⟩, fun p => p.2⟩
    · exact iff_of_false (fun e => eq (congrArg Sigma.fst e)) (fun p =>
        eq (g.symm.trans ((processRank_eq_of_class p).trans h)))
  exact aux rfl rfl


/-- Realized processes with rank in `s`, allowing arbitrary carriers. -/
def realizedProcesses (s : Set Ordinal.{0}) : Set Process :=
  {p | ∃ (V : Type) (G : SimpleGraph V), (letI := model G; V ⊨ Auxiliary.graphTheory) ∧
    processRank G ∈ s ∧ graphProcess G = p}

private theorem process_eq_nat (M N : NatModel Auxiliary.graphTheory) :
    graphProcess M.graph = graphProcess N.graph ↔ M.isoClass = N.isoClass := by
  rw [graphProcess_eq_iff M.satisfies, NatModel.isoClass_eq, ← NatModel.model_equiv_iff]
  exact ⟨fun h => (@countable_potentialIso_iff_iso lang ℕ ℕ (model M.graph)
    (model N.graph) _ _).mp h.2, fun h => ⟨M.satisfies,
      (@countable_potentialIso_iff_iso lang ℕ ℕ (model M.graph) (model N.graph) _ _).mpr h⟩⟩

/-- In the countable range, counting realized processes in any set of
ranks is equivalent to counting models on ℕ in those ranks up to isomorphism. -/
theorem realizedProcesses_card (s : Set Ordinal.{0}) (small : s ⊆ Set.Iio ω₁) :
    #(realizedProcesses s) = Cardinal.lift.{1}
      #(NatModel.isoClass '' {M : NatModel Auxiliary.graphTheory | processRank M.graph ∈ s}) := by
  let C := NatModel.isoClass '' {M : NatModel Auxiliary.graphTheory | processRank M.graph ∈ s}
  choose M low eq using fun q : C => Set.mem_image _ _ _ |>.mp q.property
  let f (q : C) : realizedProcesses s := ⟨graphProcess (M q).graph, ℕ, (M q).graph,
    (M q).satisfies, low q, rfl⟩
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext ((eq a).symm.trans (((process_eq_nat _ _).mp (congrArg Subtype.val h)).trans (eq b)))
  have sur : Function.Surjective f := by
    rintro ⟨_,V,G,sat,h,rfl⟩
    obtain ⟨N, same⟩ := countable_representative_of_processRank_lt G sat (small h)
    let q : C := ⟨N.isoClass,N, show processRank N.graph ∈ s by rwa [← processRank_eq_of_class same],rfl⟩
    exact ⟨q,Subtype.ext (((process_eq_nat (M q) N).mpr (eq q)).trans
      ((graphProcess_eq_iff sat).mpr same).symm)⟩
  simpa using Cardinal.lift_mk_eq'.mpr ⟨(Equiv.ofBijective f ⟨inj,sur⟩).symm⟩

/-- There are ℵ₁ realized processes of countable rank. -/
theorem countable_rank_processes_card :
    #(realizedProcesses (Set.Iio ω₁)) = ℵ₁ := by
  rw [realizedProcesses_card _ Set.Subset.rfl]
  have eq : NatModel.isoClass '' {M : NatModel Auxiliary.graphTheory |
      processRank M.graph ∈ Set.Iio ω₁} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    exact ⟨q.out, processRank_lt_omega_one _, Quotient.out_eq q⟩
  rw [eq, Cardinal.mk_univ, Auxiliary.graph_spectrum.1]
  simp

/-- Only countably many processes have rank at most any fixed countable δ. -/
theorem countable_processes_through (δ : Ordinal.{0}) (small : δ < ω₁) :
    (realizedProcesses (Set.Iic δ)).Countable := by
  apply le_aleph0_iff_set_countable.mp
  rw [realizedProcesses_card _ (Set.Iic_subset_Iio.mpr small)]
  rw [Cardinal.lift_le_aleph0]
  exact le_aleph0_iff_set_countable.mpr (countable_processRank_le δ small)

/-- Every countable-rank process occurs on each uncountable carrier,
even when only rigid models are admitted. -/
theorem realize_rigid_process {p : Process} (hp : p ∈ realizedProcesses (Set.Iio ω₁))
    (Y : Type) [Uncountable Y] :
    ∃ H : SimpleGraph Y, (letI := model H; Y ⊨ Auxiliary.graphTheory) ∧
      Rigid H ∧ graphProcess H = p := by
  obtain ⟨V, G, sat, h, rfl⟩ := hp
  obtain ⟨q,fixed⟩ := (mk_ne_zero_iff.mp
    ((maximal_rigid_of_processRank_lt Y sat h).trans_ne (power_ne_zero _ two_ne_zero))).some
  exact ⟨q.out.val, q.out.property.1, fixed,
    (graphProcess_eq_iff q.out.property.1).mpr q.out.property⟩

end VCSimpler.FO.TriangleGraph.Wide
