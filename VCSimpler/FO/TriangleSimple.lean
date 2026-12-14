module

public import VCSimpler.FO.HubFormulas

/-! # Simple graphs as structures in the triangle language

Reconstruct the graph on the original carrier so that satisfaction of any
further sentences can be transferred by equality of structures. -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas
open FirstOrder.Language.Structure

/-- The two graph axioms preceding the triangle schemes. -/
def simpleAxioms : lang.Theory :=
  {HubFormulas.adj.irreflexive, HubFormulas.adj.symmetric}

theorem simpleAxioms_finite : simpleAxioms.Finite :=
  (Set.finite_singleton _).insert _

theorem simpleAxioms_forall_exists {σ : lang.Sentence} (h : σ ∈ simpleAxioms) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls := by
  simp only [simpleAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl
  · exact ⟨1, _, (HubFormulas.adj.isQF _).not.isExistential, rfl⟩
  · exact ⟨2, _, ((HubFormulas.adj.isQF _).imp (HubFormulas.adj.isQF _)).isExistential, rfl⟩

variable {V : Type*}

theorem model_simpleAxioms_iff [lang.Structure V] :
    V ⊨ simpleAxioms ↔
      Std.Irrefl (fun x y : V => RelMap HubFormulas.adj ![x, y]) ∧
      Std.Symm (fun x y : V => RelMap HubFormulas.adj ![x, y]) := by
  simp only [Theory.model_iff, simpleAxioms, Set.forall_mem_insert, Set.forall_mem_singleton,
    Relations.realize_irreflexive, Relations.realize_symmetric]

theorem model_simpleAxioms (G : SimpleGraph V) :
    letI := model G
    V ⊨ simpleAxioms := by
  let := model G
  exact model_simpleAxioms_iff.mpr ⟨G.loopless, G.symm⟩

/-- The language has no function symbols and adjacency is its only relation.
Reading off this relation recovers the given structure exactly. -/
theorem exists_graph_model (V : Type) [M : lang.Structure V] (h : V ⊨ simpleAxioms) :
    ∃ G : SimpleGraph V, model G = M := by
  obtain ⟨irr, sym⟩ := model_simpleAxioms_iff.mp h
  let G : SimpleGraph V :=
    { Adj := fun x y => RelMap HubFormulas.adj ![x, y]
      symm := sym
      loopless := irr }
  refine ⟨G, ?_⟩
  ext
  case funMap n f xs => exact nomatch f
  case RelMap n r xs =>
    match n, r with
    | 2, .adj =>
      change RelMap HubFormulas.adj ![xs 0, xs 1] ↔ RelMap HubFormulas.adj xs
      have eta : ![xs 0, xs 1] = xs := by
        funext i
        fin_cases i <;> rfl
      rw [eta]

end VCSimpler.FO.TriangleGraph
