module

public import VCSimpler.FO.AuxiliaryFiniteIso
public import VCSimpler.FO.TriangleHom

/-! # From finite levels to the elementary maps of the graph theory -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

theorem auxiliary_complete (sat : theory.IsSatisfiable) : theory.IsComplete :=
  finiteRelationIsomorphisms.isComplete sat

theorem graph_complete (sat : theory.IsSatisfiable) : graphTheory.IsComplete :=
  TriangleGraph.theory_isComplete theory sat (fun X _ => infinite X X.is_model)
    finiteRelationIsomorphisms

theorem auxiliary_modelComplete {M N : Type*} [lang.Structure M] [lang.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ theory] [N ⊨ theory] (f : M ↪[lang] N) :
    ∃ e : M ↪ₑ[lang] N, e.toEmbedding = f :=
  finiteRelationExtensions.modelComplete f

theorem graph_modelComplete {M N : Type*}
    [HubFormulas.lang.Structure M] [HubFormulas.lang.Structure N]
    [Nonempty M] [Nonempty N] [a : M ⊨ graphTheory] [b : N ⊨ graphTheory]
    (f : M ↪[HubFormulas.lang] N) : ∃ e : M ↪ₑ[HubFormulas.lang] N, e.toEmbedding = f := by
  have : M ⊨ TriangleGraph.theory theory := a
  have : N ⊨ TriangleGraph.theory theory := b
  exact TriangleGraph.theory_modelComplete theory (fun X _ => infinite X X.is_model)
    finiteRelationExtensions f

/-- The homomorphism itself is elementary in the language with adjacency alone. -/
theorem elementary_of_hom {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H) :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    V ⊨ graphTheory → W ⊨ graphTheory →
      ∃ F : V ↪ₑ[HubFormulas.lang] W, ∀ x, F x = f x :=
  graph_hom_elementary finiteRelationExtensions G H f

end VCSimpler.FO.Auxiliary
