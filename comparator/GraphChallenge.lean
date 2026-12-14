import Mathlib.ModelTheory.Types
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Topology.Constructions
import Mathlib.Topology.Perfect
import Mathlib.SetTheory.Cardinal.Aleph

/-! # Reference statement for the first-order Vaught conjecture

Only Mathlib is used. A structure has one binary relation and no functions.
The isomorphism relation and the topology are given directly on graphs.
-/

namespace VCSimpler.FO.HubFormulas

inductive Rel : ℕ → Type
  | adj : Rel 2

def lang : FirstOrder.Language := ⟨fun _ => Empty, Rel⟩

@[instance_reducible] def model {V : Type*} (G : SimpleGraph V) : lang.Structure V where
  funMap f := nomatch f
  RelMap | .adj => fun v => G.Adj (v 0) (v 1)

end VCSimpler.FO.HubFormulas

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

structure NatModel (T : lang.Theory) where
  graph : SimpleGraph ℕ
  satisfies : letI := model graph; ℕ ⊨ T

end VCSimpler.FO.TriangleGraph

namespace GraphChallenge

open FirstOrder FirstOrder.Language Cardinal
open VCSimpler.FO.HubFormulas VCSimpler.FO.TriangleGraph

def iso (T : lang.Theory) : Setoid (NatModel T) where
  r G H := Nonempty (G.graph ≃g H.graph)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

open Classical in
noncomputable def coordinates {T : lang.Theory} (M : NatModel T) (i j : ℕ) : Bool :=
  decide (M.graph.Adj i j)

@[instance_reducible] noncomputable def topology (T : lang.Theory) : TopologicalSpace (NatModel T) :=
  TopologicalSpace.induced coordinates inferInstance

/-- Smallness, completeness, graph structure and diameter, elementary
homomorphisms, universal-existential axiomatizability and the two
spectrum conclusions. No computability assertion is made here. -/
def Statement : Prop :=
    ∃ T : lang.Theory,
      T.IsComplete ∧
      (∀ α : Type, [Finite α] → Countable (T.CompleteType α)) ∧
      (∀ (V : Type) [M : lang.Structure V], V ⊨ T →
        Infinite V ∧ ∃ G : SimpleGraph V, model G = M ∧ G.ediam = 3) ∧
      (∀ (M N : Type) [lang.Structure M] [lang.Structure N] [Nonempty M] [Nonempty N]
        [M ⊨ T] [N ⊨ T] (f : M →[lang] N), ∃ e : M ↪ₑ[lang] N, e.toHom = f) ∧
      (∃ A : lang.Theory,
        (∀ ⦃σ⦄, σ ∈ A →
          ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls) ∧
        ∀ (M : Type) [lang.Structure M], M ⊨ A ↔ M ⊨ T) ∧
      #(Quotient (iso T)) = ℵ₁ ∧
      ∀ P : Set (NatModel T), @Perfect _ (topology T) P → P.Nonempty →
        ∃ G ∈ P, ∃ H ∈ P, G ≠ H ∧ Nonempty (G.graph ≃g H.graph)

end GraphChallenge
