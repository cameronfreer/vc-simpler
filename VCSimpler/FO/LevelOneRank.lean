module

public import VCSimpler.FO.AuxiliaryLevelOneLifeGraph
public import VCSimpler.FO.RankComparison
public import VCSimpler.FO.SurvivorAgreement

/-! # A lower bound witnessed on one isolated type in a path model -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language Ordinal TauCeti Auxiliary Auxiliary.Survival
open TriangleGraph.CutLift (Center)
open scoped Classical

variable {V : Type} {G : SimpleGraph V}
  (sat : letI := HubFormulas.model G; V ⊨ graphTheory)

include sat

/-- All level-one edges have the same graph type, hence agree to depth ω.
The graph language is finite even though the auxiliary language is infinite. -/
theorem levelOne_bf_omega (x y : V) :
    letI := HubFormulas.model G
    Rado.graphEdge.Realize (fun _ => x) → Rado.graphEdge.Realize (fun _ => y) →
      BFEquiv (L := HubFormulas.lang) (ω : Ordinal.{0}) 1 ![x] ![y] := by
  let := HubFormulas.model G
  let : V ⊨ graphTheory := sat
  let : Nonempty V := ⟨x⟩
  intro hx hy
  have same : graphTheory.typeOf (fun _ : Unit => x) = graphTheory.typeOf (fun _ : Unit => y) :=
    Rado.isolated_T.unique (Theory.CompleteType.formula_mem_typeOf.mpr hx)
      (Theory.CompleteType.formula_mem_typeOf.mpr hy)
  apply graph_bf_omega
  intro φ
  let ψ := Formula.relabel (fun _ : Fin 1 => ()) φ
  have iff : ψ.Realize (fun _ => x) ↔ ψ.Realize (fun _ => y) := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := graphTheory), same,
      Theory.CompleteType.formula_mem_typeOf]
  simp only [ψ, Formula.realize_relabel] at iff
  have eq (z : V) : (fun _ : Unit => z) ∘ (fun _ : Fin 1 => ()) = ![z] := by
    funext i
    fin_cases i
    rfl
  rwa [eq,eq] at iff

variable [Countable V]

/-- Nonconjugate representatives agreeing to depth δ witness a strictly
larger orbit rank on the first vertex. -/
theorem orbitRank_gt_of_no_aut {δ : Ordinal.{0}} (x y : Center G) :
    letI := HubFormulas.model G
    letI := T2.decode Auxiliary.lang G
    BFEquiv (L := HubFormulas.lang) δ 1 ![x.val] ![y.val] →
    (¬ ∃ e : Center G ≃[Auxiliary.lang] Center G, e x = y) →
    δ < orbitRank (L := HubFormulas.lang) ![x.val] := by
  let := HubFormulas.model G
  let := T2.decode Auxiliary.lang G
  intro h ne
  obtain ⟨law, pres⟩ := decode_model Auxiliary.theory G sat
  have := Auxiliary.infinite _ law
  by_contra! small
  obtain ⟨σ, hit⟩ := (mem_orbitStable_iff_of_countable ..).mp
    ((orbitRank_le_iff ..).mp small) _ h
  exact ne ((center_aut_iff pres x y).mp ⟨σ, congrFun hit 0⟩)

/-- Every level-one edge in a countable path model has orbit rank above ω.
Two different finite lifetimes already prevent a single orbit at depth ω. -/
theorem omega_lt_levelOne_orbitRank (x : Center G) :
    letI := HubFormulas.model G
    letI := T2.decode Auxiliary.lang G
    ∀ (A : Auxiliary.Laws (Center G)), A.order.Cofinal → ∀ {p : ℕ → Center G},
      MarkedPath p → Rado.E x → ω < orbitRank (L := HubFormulas.lang) ![x.val] := by
  let := HubFormulas.model G
  let := T2.decode Auxiliary.lang G
  intro A c p hp hx
  obtain ⟨f, hf, sep⟩ := separated_lifetimes A c hp
  have hit (i : ℕ) := levelOne_bf_omega sat x.val (f i).val
    ((Rado.realize_graphEdge G _).mpr ⟨x,rfl,hx⟩)
    ((Rado.realize_graphEdge G _).mpr ⟨f i,rfl,(hf i).1⟩)
  by_contra! small
  have sends (i : ℕ) : ∃ e : Center G ≃[Auxiliary.lang] Center G, e x = f i := by
    by_contra ne
    exact small.not_gt (orbitRank_gt_of_no_aut sat x (f i) (hit i) ne)
  obtain ⟨e, eq⟩ := sends 0
  obtain ⟨u, hu⟩ := sends 1
  exact Nat.zero_ne_one ((sep 0 1).mp ⟨u.comp e.symm, by rw [← eq]; simp [hu]⟩)

/-- This holds even if the marked path carries no survivors. -/
theorem omega_lt_path_processRank :
    letI := T2.decode Auxiliary.lang G
    ∀ (A : Auxiliary.Laws (Center G)), A.order.Cofinal → ∀ {p : ℕ → Center G},
      MarkedPath p → ω < processRank G := by
  let := HubFormulas.model G
  let := T2.decode Auxiliary.lang G
  intro A c p hp
  obtain ⟨x, hx, _⟩ := exists_diesAt A hp 0
  exact (omega_lt_levelOne_orbitRank sat x A c hp hx).trans_le
    (orbitRank_le_selfStabilizationOrdinal _)

end VCSimpler.FO.TriangleGraph.Wide
