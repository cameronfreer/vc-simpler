module

public import VCSimpler.FO.AuxiliarySmallBounds
public import VCSimpler.FO.AuxiliaryExceptionCount

/-! # Smallness of the auxiliary theory and the graph theory

Every complete type occurs in a countable model whose thresholds have
a common upper bound. Such models are among the exceptional models.
Counting tuples in a representative of each isomorphism class proves
smallness in the sense of Mathlib's complete types.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph

namespace Smallness

variable {α : Type}

/-- The graph as a model of the first-order theory of adjacency. -/
noncomputable def graphModel (G : NatModel graphTheory) : Theory.ModelType.{0,0,0} graphTheory :=
  @Theory.ModelType.of _ graphTheory ℕ (HubFormulas.model G.graph) G.satisfies inferInstance

/-- Realize a type, including types of tuples of tips, in a graph on ℕ
with an upper bound for the thresholds of its decoded structure. -/
theorem graph_realization [Countable α] (p : graphTheory.CompleteType α) :
    ∃ G : NatModel graphTheory, p ∈ graphTheory.realizedTypes (graphModel G) α ∧
      (letI := HubFormulas.model G.graph
       ∃ x : ℕ, ∀ i, (graphAbove i).Realize (fun _ => x)) := by
  have : Countable HubFormulas.lang.Symbols := by
    unfold Language.Symbols
    have : ∀ n, Countable (HubFormulas.lang.Functions n) :=
      fun _ => inferInstanceAs (Countable Empty)
    infer_instance
  obtain ⟨str,h,real,bound⟩ := graph_bounds.realize_nat p
  obtain ⟨G,eq,_⟩ := TriangleGraph.models_are_graphs theory ℕ h
  subst str
  exact ⟨⟨G,h⟩,real,bound⟩

theorem auxiliary_realization [Countable α] (p : theory.CompleteType α) :
    ∃ A : Theory.ModelType.{0,0,0} theory, Countable A ∧ p ∈ theory.realizedTypes A α ∧
      ¬ ((model_iff A).mp A.is_model).order.Cofinal := by
  have : Countable lang.Symbols := by
    unfold Language.Symbols
    have : ∀ n, Countable (lang.Functions n) := fun _ => inferInstanceAs (Countable Empty)
    infer_instance
  obtain ⟨str,h,real,x,bound⟩ := auxiliary_bounds.realize_nat p
  exact ⟨Theory.ModelType.of theory ℕ,inferInstanceAs (Countable ℕ),real,
    not_cofinal ((model_iff ℕ).mp h).order (x := x) bound⟩

/-- The auxiliary classification uses the order and near levels
together with the number of elements in no sort. -/
noncomputable def code (A : Theory.ModelType.{0,0,0} theory) : Exceptional.Code :=
  let a := (model_iff A).mp A.is_model
  (orderPathCode a.order a.nodes a.marks,(Exceptional.unused A).encard)

end Smallness

open Smallness

/-- Smallness in the original graph language, with arbitrary finite
variable sets and no restrictions on the realizing tuples. -/
theorem graphTheory_small (α : Type) [Finite α] : Countable (graphTheory.CompleteType α) := by
  choose G real bound using fun p : graphTheory.CompleteType α => graph_realization p
  let code := NatModel.isoClass ∘ G
  have small : (Set.range code).Countable := by
    apply Exceptional.missing.mono
    rintro _ ⟨p,rfl⟩
    obtain ⟨x,high⟩ := bound p
    exact ⟨G p,no_height (G p).graph x high,rfl⟩
  refine countable_of_codes (graphModel ∘ G) (fun _ => inferInstanceAs (Countable ℕ))
    code small ?_ (fun p => ⟨p,real p⟩)
  intro p q eq
  exact (NatModel.model_equiv_iff (G p).graph (G q).graph).mpr
    ((NatModel.isoClass_eq (G p) (G q)).mp eq)

/-- Smallness of the auxiliary theory, using the same upper bound
construction directly on its order sort. -/
theorem theory_small (α : Type) [Finite α] : Countable (theory.CompleteType α) := by
  choose A cnt real bound using fun p : theory.CompleteType α => auxiliary_realization p
  refine countable_of_codes A cnt (Smallness.code ∘ A) (Set.to_countable _) ?_
    (fun p => ⟨p,real p⟩)
  intro p q eq
  have := cnt p
  have := cnt q
  exact Exceptional.isomorphic ((model_iff _).mp (A p).is_model)
    ((model_iff _).mp (A q).is_model) (fun h => bound p h.1)
    (congrArg Prod.fst eq) (congrArg Prod.snd eq)

end VCSimpler.FO.Auxiliary
