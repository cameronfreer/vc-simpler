module

public import VCSimpler.FO.WideRankFormula
public import VCSimpler.FO.WideComparePotential

/-! # A finite bound beyond ω for graphs with finitely many survivors

Play one representative of each survivor on the source side. The resulting
block match covers the entire finite system, so it lifts to an automorphism
of the decoded centers, including when the survivor system is empty.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language Finset Ordinal TauCeti Auxiliary
open Auxiliary.LabelRead Auxiliary.Survival Unsigned.System
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph

attribute [local instance] decoded centerDec

private theorem iso_of_full_left {X : Type} [DecidableEq X] [Fintype X]
    {S : Unsigned.System X} (d : BlockMatch S S)
    (full : Finset.univ ⊆ d.leftBlock.val) :
    ∃ φ : Iso S S, ∀ x y, d.rel x y → φ x = y := by
  have forth : BlockMatch.Forth (fun q => q = d) := by
    intro q hq x
    subst q
    obtain ⟨i,_,eq⟩ := mem_map.mp (full (mem_univ x))
    exact ⟨d,rfl,le_rfl,d.right i,i,eq,rfl⟩
  obtain ⟨f,along,_⟩ := BlockMatch.exists_embedding (p := d) (P := fun q => q = d) rfl forth
  let e := Equiv.ofBijective f.toEmbedding
    ⟨f.toEmbedding.injective,Finite.surjective_of_injective f.toEmbedding.injective⟩
  exact ⟨⟨e,f.part,f.grade,f.row⟩,along⟩

variable {V : Type} [Countable V] {G : SimpleGraph V}
  {A : Auxiliary.Laws (Center G)} {p : ℕ → Center G}

private theorem finite_owner_match [Fintype (Point A p)] (c : A.order.Cofinal)
    (hp : MarkedPath p) {n : ℕ} {a b : Fin n → Center G}
    (h : WideCompare.Depth (0 + (Finset.univ : Finset (Point A p)).card) a b) :
    ∃ e : Center G ≃[lang] Center G, e ∘ a = b := by
  obtain ⟨x,cover⟩ := WideCompare.request A hp Finset.univ
  obtain ⟨y,hy⟩ := h.append x
  obtain ⟨F,_,k,hk⟩ := eventually_suitable_orderBound (A := A) c hp (Fin.append a x)
  obtain ⟨H,_,l,hl⟩ := eventually_suitable (A := A) c hp (Fin.append b y)
  obtain ⟨s,bound⟩ := hk (max k l) (le_max_left ..)
  have t := hl (max k l) (le_max_right ..)
  unfold WideCompare.Depth at hy
  rw [add_zero] at hy
  obtain ⟨m⟩ := graph_bf_generated_match hy A A c hp hp (max k l)
  obtain ⟨d,ok,left,_⟩ := m.exists_allowed s t c c hp hp
  have full : Finset.univ ⊆ d.leftBlock.val := by
    rw [left]
    apply cover _ s
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.natAdd n i,by rw [Fin.append_right]⟩
  obtain ⟨e,eq⟩ := lift_allowed s t bound ok (iso_of_full_left d full)
  refine ⟨e,funext fun i => ?_⟩
  simpa only [Function.comp_apply,Fin.append_left] using congrFun eq (Fin.castAdd (Finset.univ : Finset (Point A p)).card i)

/-- One move per survivor after the initial graph depth suffices uniformly
over all tuples. -/
theorem processRank_le_of_finite_points [Finite (Point A p)]
    (sat : letI := HubFormulas.model G; V ⊨ Auxiliary.graphTheory)
    (c : A.order.Cofinal) (hp : MarkedPath p) :
    processRank G ≤ ω + 1 + (Nat.card (Point A p) : Ordinal.{0}) := by
  let := Fintype.ofFinite (Point A p)
  let := HubFormulas.model G
  rw [processRank,selfStabilizationOrdinal_eq_iSup_orbitRank,add_assoc]
  apply Ordinal.iSup_le
  rintro ⟨n,x⟩
  obtain ⟨a,ha⟩ := exists_owners (TriangleGraph.decode_model Auxiliary.theory G sat).2.laws x
  apply graph_orbitRank_le_of_owner_match sat x a ha
  intro b h
  apply finite_owner_match (A := A) c hp
  simpa only [WideCompare.Depth,zero_add,Finset.card_univ,
    Nat.card_eq_fintype_card,add_assoc] using h

/-- A countable graph with a marked path and no infinite survivor system
has process rank strictly below ω + ω. -/
theorem processRank_lt_of_finite_survivors
    (sat : letI := HubFormulas.model G; V ⊨ Auxiliary.graphTheory)
    (path : ∃ ξ, Auxiliary.GraphHeight G ξ)
    (miss : ¬ ∃ ξ, Auxiliary.InfiniteSystemAt G ξ) :
    processRank G < ω + ω := by
  obtain ⟨ξ,A,c,p,hp,ht⟩ := path
  have : Finite (Point (M := Center G) A p) := by
    by_contra h
    exact miss ⟨ξ,A,c,p,hp,⟨h⟩,ht⟩
  apply lt_of_le_of_lt (processRank_le_of_finite_points (A := A) sat c hp)
  rw [add_assoc]
  exact add_lt_add_right (by simpa using natCast_lt_omega0 (1 + Nat.card (Point A p))) ω

end VCSimpler.FO.TriangleGraph.Wide
