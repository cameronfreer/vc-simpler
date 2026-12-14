module

public import VCSimpler.FO.AuxiliaryElementary
public import VCSimpler.FO.TrianglePositiveStrict

/-! # Corollary 3.4. Existential positive elimination for the graph theory

Every homomorphism between models of T is elementary. Compactness of
pointed positive diagrams and of the space of types therefore gives
an equivalent existential positive formula in the graph language.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph

/-- The homomorphism theorem on arbitrary adjacency structures satisfying T. -/
theorem graphTheory_elementaryHoms : Positive.ElementaryHoms graphTheory := by
  intro M N strM strN h k f hom
  obtain ⟨G,e,_⟩ := TriangleGraph.models_are_graphs theory M h
  obtain ⟨H,d,_⟩ := TriangleGraph.models_are_graphs theory N k
  subst strM
  subst strN
  let F : G →g H := ⟨f,fun {x y} => hom x y⟩
  exact elementary_of_hom G H F h k

/-- Two complete types agree if one contains the positive part of the other. -/
theorem graphTheory_positive_type_eq {α : Type} {p q : graphTheory.CompleteType α}
    (inc : ∀ ψ : HubFormulas.lang.Formula α, IsExistentialPositive ψ →
      Formula.equivSentence ψ ∈ p → Formula.equivSentence ψ ∈ q) : p = q :=
  graphTheory_elementaryHoms.type_eq inc

private theorem simple_in_graphTheory : simpleAxioms ⊆ graphTheory :=
  fun _ h => Or.inl (Or.inl (Or.inl h))

/-- Elimination with a positivity derivation using only atoms,
conjunction, disjunction and existential quantification. The bound
variables stay in their original positions. -/
theorem graphTheory_positive_bounded {α : Type*} {n : ℕ}
    (φ : HubFormulas.lang.BoundedFormula α n) :
    ∃ ψ : HubFormulas.lang.BoundedFormula α n,
      TriangleGraph.IsPositive ψ ∧ ψ.IsExistential ∧ (φ ⇔[graphTheory] ψ) :=
  graphTheory_elementaryHoms.eliminate_bounded simple_in_graphTheory φ

/-- Semantic elimination in T, with exactly the original variable type. -/
theorem graphTheory_positive {α : Type} (φ : HubFormulas.lang.Formula α) :
    ∃ ψ : HubFormulas.lang.Formula α, IsExistentialPositive ψ ∧ ψ.IsExistential ∧
      (φ ⇔[graphTheory] ψ) := by
  obtain ⟨ψ,pos,_,eq⟩ := graphTheory_elementaryHoms.eliminate_strict simple_in_graphTheory φ
  exact ⟨ψ,pos,pos.isExistential,eq⟩

/-- The normal form with its witness count exposed. Its matrix has
only equality and adjacency atoms, conjunctions and disjunctions. -/
theorem graphTheory_positive_matrix {α : Type*} (φ : HubFormulas.lang.Formula α) :
    ∃ n, ∃ χ : HubFormulas.lang.BoundedFormula α n,
      TriangleGraph.IsPositive χ ∧ χ.IsQF ∧ (φ ⇔[graphTheory] χ.exs) := by
  obtain ⟨ψ,pos,ex,eq⟩ := graphTheory_positive_bounded φ
  obtain ⟨n,χ,raw,qf,e⟩ := pos.matrix ex
  exact ⟨n,χ,raw,qf,by rw [← e]; exact eq⟩

/-- The parameter-free case uses the same language and theory. -/
theorem graphTheory_positive_sentence (σ : HubFormulas.lang.Sentence) :
    ∃ τ : HubFormulas.lang.Sentence, IsExistentialPositive τ ∧ τ.IsExistential ∧
      (σ ⇔[graphTheory] τ) :=
  graphTheory_positive σ

/-- The core statement for Mathlib homomorphisms, in arbitrary model
universes. Apply preservation to positive equivalents of a formula
and its negation. -/
theorem graphTheory_modelCompleteCore {M N : Type*}
    [HubFormulas.lang.Structure M] [HubFormulas.lang.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ graphTheory] [N ⊨ graphTheory]
    (f : M →[HubFormulas.lang] N) :
    ∃ e : M ↪ₑ[HubFormulas.lang] N, e.toHom = f := by
  have preserve {n : ℕ} (φ : HubFormulas.lang.Formula (Fin n)) (v : Fin n → M) :
      φ.Realize v → φ.Realize (f ∘ v) := by
    obtain ⟨ψ,pos,_,eq⟩ := graphTheory_positive_bounded φ
    rw [eq.realize_iff,eq.realize_iff]
    intro h
    exact (Formula.boundedFormula_realize_eq_realize ψ _ _).mp (pos.map f h)
  refine ⟨⟨f,?_⟩,rfl⟩
  intro n φ v
  refine ⟨fun h => ?_,preserve φ v⟩
  by_contra no
  exact Formula.realize_not.mp (preserve φ.not v (Formula.realize_not.mpr no)) h

end VCSimpler.FO.Auxiliary
