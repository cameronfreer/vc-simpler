module

public import VCSimpler.FO.AuxiliaryBlockMaps
public import VCSimpler.FO.AuxiliaryFinite
public import VCSimpler.FO.AuxiliarySupport

/-! # The auxiliary and graph theories

The same block transport test is imposed on a structure at every level
and on the two finite diagrams indexing an instance of S5. All diagram
relations have finite arity. The interpreted theory has one binary relation.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

/-- S1 through S5. -/
noncomputable def theory : lang.Theory :=
  localTheory ∪ mapWeightTheory ∪ mapBlockTheory ∪ legalExtensionTheory MapBlockLaws

theorem local_subset : localTheory ⊆ theory :=
  fun _ h => .inl (.inl (.inl h))

theorem theory_forall_exists {σ : lang.Sentence} (h : σ ∈ theory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  rcases h with (((h | h) | h) | h)
  · exact localTheory_forall_exists h
  · exact mapWeightTheory_forall_exists h
  · exact mapBlockTheory_forall_exists h
  · exact legalExtensionTheory_forall_exists h

structure Laws (M : Type) [lang.Structure M] : Prop extends LocalLaws M where
  mapWeights : ∀ (n : ℕ) [NeZero n], MapWeightLaws n M
  blocks : ∀ (n : ℕ) [NeZero n], MapBlockLaws n M
  extend : ∀ (I U X : Type) [Finite I] [Finite U] [Finite X] (q : ExtensionRequest I U X),
    q.Legal MapBlockLaws → q.Holds M

theorem model_iff (M : Type) [lang.Structure M] : M ⊨ theory ↔ Laws M := by
  simp only [theory, Theory.model_union_iff, model_local_iff, model_mapWeight_iff,
    model_mapBlock_iff, model_legalExtension_iff]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

theorem infinite (M : Type) [lang.Structure M] (h : M ⊨ theory) : Infinite M :=
  infinite_of_model (h.mono (order_subset_local.trans local_subset))

/-- The maps are allowed to lose edges or identify images. Eventually
the remaining vertex sets all have admitted tables on their supports. -/
theorem Laws.eventual_blocks {M : Type} [lang.Structure M] [DecidableEq M]
    (l : Laws M) (cofinal : l.order.Cofinal) {start : ℕ} (U : ℕ → Finset M)
    (vert : ∀ i, ∀ x ∈ U i, Vertex (start+i) x)
    (step : ∀ i, ∃ z : M, ImageCover (start+i+1) z ↑(U i) ↑(U (i+1))) :
    ∃ k, ∀ i ≥ k,
      let F := edgesOn l.toLocalLaws (start+i+1) (U i)
      let W := F.biUnion id
      F.card ≤ start+i+1 ∧ edgesOn l.toLocalLaws (start+i+1) W = F ∧
      Permitted admitted (readTable (index W) (thresholds l.toLocalLaws (start+i+1))) := by
  obtain ⟨k,hk⟩ := eventually_light_of_image_covers l.order l.weights l.mapWeights
    cofinal (S := fun i => ↑(U i)) (fun i => (U i).finite_toSet) step
  refine ⟨k, fun i hi => ?_⟩
  obtain ⟨_,eq,table⟩ := supported_table l.toLocalLaws (n := start+i+1) (U i) (vert i) (hk i hi)
  exact ⟨edgesOn_bound l.toLocalLaws (n := start+i+1) (U i) (vert i) (hk i hi),eq,table⟩

/-- T in the language of simple graphs. -/
noncomputable def graphTheory : HubFormulas.lang.Theory :=
  TriangleGraph.theory theory

theorem graph_partition {V : Type} (G : SimpleGraph V) :
    letI := HubFormulas.model G
    V ⊨ graphTheory → HensonPartition G :=
  centered_partition local_subset G

theorem graph_iso_iff {V W : Type} [Countable V] [Countable W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    letI := TriangleGraph.T2.decode lang G
    letI := TriangleGraph.T2.decode lang H
    V ⊨ graphTheory → W ⊨ graphTheory →
      (Nonempty (G ≃g H) ↔
        Nonempty ({x // TriangleGraph.Owner G x} ≃[lang] {y // TriangleGraph.Owner H y})) :=
  TriangleGraph.decoded_iso_iff theory infinite G H

end VCSimpler.FO.Auxiliary
