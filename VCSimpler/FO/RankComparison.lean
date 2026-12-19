module

public import VCSimpler.FO.DecodeRank
public import VCSimpler.FO.EncodeRank
public import VCSimpler.FO.GraphInternalRank

/-! # Comparing the ranks of a graph model and its decoded centers

A match of centers at the graph tuple's orbit rank lifts to a graph match
at that same depth. Orbit stability upgrades it to every depth ω + β,
so decoding gives agreement at every β. Taking suprema gives both rank
bounds without any restriction on the ranks or the size of the model.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas Ordinal TauCeti CutLift

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {n : ℕ} {δ : Ordinal.{0}}
  (g : letI := model G; V ⊨ Auxiliary.graphTheory)

include g

/-- The orbit rank of a decoded tuple is bounded by that of its entries
viewed as graph vertices. -/
theorem decode_orbitRank_le_graph (a : Fin n → Center G) :
    letI := model G
    letI := T2.decode Auxiliary.lang G
    orbitRank (L := Auxiliary.lang) a ≤ orbitRank (L := lang) (Subtype.val ∘ a) := by
  let := model G
  let := T2.decode Auxiliary.lang G
  apply orbitRank_le
  rw [mem_orbitStable_iff]
  intro b h β
  have stable := (mem_orbitStable_iff ..).mp
    (orbitRank_mem_orbitStable (L := lang) (Subtype.val ∘ a))
  exact decode_bf_of_graph_bf (stable _ (graph_bf_of_decode_bf g g h) (ω + β))

/-- Decoding a model cannot increase its least simultaneous stabilization level. -/
theorem decode_rank_le_processRank :
    letI := T2.decode Auxiliary.lang G
    selfStabilizationOrdinal (L := Auxiliary.lang) (Center G) ≤ processRank G := by
  let := model G
  let := T2.decode Auxiliary.lang G
  rw [selfStabilizationOrdinal_eq_iSup_orbitRank]
  exact Ordinal.iSup_le fun p =>
    (decode_orbitRank_le_graph g p.2).trans (orbitRank_le_selfStabilizationOrdinal _)

/-- The same comparison holds for the supremum of the successors of tuple ranks. -/
theorem decode_internalRank_le_graphInternalRank :
    letI := T2.decode Auxiliary.lang G
    internalScottRank (L := Auxiliary.lang) (Center G) ≤ graphInternalRank G := by
  let := model G
  let := T2.decode Auxiliary.lang G
  rw [internalScottRank_le_iff]
  exact fun _ a => (decode_orbitRank_le_graph g a).trans_lt (orbitRank_lt_internalScottRank _)

variable (k : letI := model H; W ⊨ Auxiliary.graphTheory)

include k

/-- When δ absorbs an initial ω, the graph and decoded back-and-forth
relations agree on center tuples, even between different models. -/
theorem graph_bf_iff_decode_bf (absorb : ω + δ = δ)
    {a : Fin n → Center G} {b : Fin n → Center H} :
    @BFEquiv lang _ V W (model G) (model H) δ n (Subtype.val ∘ a) (Subtype.val ∘ b) ↔
    @BFEquiv Auxiliary.lang _ (Center G) (Center H)
      (T2.decode Auxiliary.lang G) (T2.decode Auxiliary.lang H) δ n a b := by
  refine ⟨fun h => decode_bf_of_graph_bf ?_, graph_bf_of_decode_bf g k⟩
  rwa [absorb]

/-- Empty-tuple agreement at an absorbing depth is also equivalent. -/
theorem graph_bf_empty_iff_decode_bf (absorb : ω + δ = δ) :
    @BFEquiv lang _ V W (model G) (model H) δ 0 Fin.elim0 Fin.elim0 ↔
    @BFEquiv Auxiliary.lang _ (Center G) (Center H)
      (T2.decode Auxiliary.lang G) (T2.decode Auxiliary.lang H) δ 0 Fin.elim0 Fin.elim0 := by
  refine ⟨fun h => decode_bf_empty_of_graph_bf ?_, graph_bf_empty_of_decoded g k⟩
  rwa [absorb]

end VCSimpler.FO.TriangleGraph.Wide
