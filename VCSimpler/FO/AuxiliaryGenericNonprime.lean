module

public import VCSimpler.FO.AuxiliaryGenericGraphs
public import VCSimpler.FO.AuxiliaryPrimeEmbeddingGraph

/-! # A model with a marked path cannot be prime -/

public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language
open TriangleGraph (NatModel)

theorem MarkedPath.map {M N : Type} [lang.Structure M] [lang.Structure N]
    {p : ℕ → M} (h : MarkedPath p) (e : M ↪[lang] N) : MarkedPath (e ∘ p) where
  marked i := by
    have eq : e ∘ ![p i] = ![e (p i)] := by funext j; fin_cases j; rfl
    unfold Marked
    rw [Function.comp_apply, ← eq, e.map_rel]
    exact h.marked i
  parent i := by
    have eq : e ∘ ![p (i+1), p i] = ![e (p (i+1)), e (p i)] := by
      funext j; fin_cases j <;> rfl
    unfold Parent
    rw [Function.comp_apply, Function.comp_apply, ← eq, e.map_rel]
    exact h.parent i

/-- Embeddings carry an entire marked path into the decoded target.
The prime model has no near node even at the first level. -/
theorem GraphHeight.no_embedding_into_prime {G H : NatModel graphTheory} {ξ : Ordinal.{0}}
    (h : GraphHeight G.graph ξ) (prime : PrimeModel.GraphCandidate H.graph) :
    IsEmpty (G.graph ↪g H.graph) := by
  let := TriangleGraph.T2.decode lang G.graph
  let := TriangleGraph.T2.decode lang H.graph
  obtain ⟨g,p⟩ := TriangleGraph.decode_model theory G.graph G.satisfies
  obtain ⟨k,q⟩ := TriangleGraph.decode_model theory H.graph H.satisfies
  have := infinite _ g
  have := infinite _ k
  obtain ⟨_,_,z,hz,_⟩ := h
  obtain ⟨L,_,_,miss⟩ := prime
  refine ⟨fun f => ?_⟩
  obtain ⟨e,_⟩ := p.descend_structure q f
  exact miss 0 ⟨e (z 0),(hz.map e).near L.marks 0⟩

private theorem induced {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    (V ↪ₑ[HubFormulas.lang] W) → Nonempty (G ↪g H) := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  intro e
  exact ⟨{ toEmbedding := e.toEmbedding.toEmbedding
           map_rel_iff' := fun {x y} => e.toEmbedding.map_rel HubFormulas.adj ![x,y] }⟩

/-- No generic graph associated with a countable linear order is prime. -/
theorem GenericGraphs.not_prime (J : Type) [LinearOrder J] [Countable J] :
    letI := HubFormulas.model (graph J).graph
    ¬ ∀ (Y : Type) [HubFormulas.lang.Structure Y], Y ⊨ graphTheory →
      Nonempty (ℕ ↪ₑ[HubFormulas.lang] Y) := by
  let := HubFormulas.model (graph J).graph
  intro prime
  obtain ⟨H,hH⟩ := PrimeModel.exists_graph
  obtain ⟨e⟩ := @prime ℕ (HubFormulas.model H.graph) H.satisfies
  obtain ⟨f⟩ := induced (graph J).graph H.graph e
  exact ((height J).no_embedding_into_prime hH).false f

end VCSimpler.FO.Auxiliary
