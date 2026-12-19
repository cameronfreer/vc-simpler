import Mathlib.Computability.RE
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

section

local instance graphFunctions : Encodable (Σ i, lang.Functions i) where
  encode v := nomatch v.2
  decode _ := none
  encodek v := nomatch v.2

local instance graphRelations : Encodable (Σ i, lang.Relations i) where
  encode _ := 0
  decode n := if n = 0 then some ⟨2, Rel.adj⟩ else none
  encodek := by
    rintro ⟨n, r⟩
    change Rel n at r
    cases r
    rfl

/-- Mathlib syntax lists at arity zero, with adjacency assigned code zero. -/
def sentenceCode (σ : lang.Sentence) : ℕ :=
  Encodable.encode (0, σ.listEncode)

end

def consequences (T : lang.Theory) (x : ℕ) : Prop :=
  ∃ σ : lang.Sentence, sentenceCode σ = x ∧ T ⊨ᵇ σ

def axiomCodes (A : lang.Theory) (x : ℕ) : Prop :=
  ∃ σ ∈ A, sentenceCode σ = x

/-- The two algorithms act on sentence codes, rejecting invalid inputs.
The axiom set and its deductive closure are checked separately. -/
def Statement : Prop :=
    ∃ T : lang.Theory,
      T.IsComplete ∧
      ComputablePred (consequences T) ∧
      (∀ α : Type, [Finite α] → Countable (T.CompleteType α)) ∧
      (∀ (V : Type) [M : lang.Structure V], V ⊨ T →
        Infinite V ∧ ∃ G : SimpleGraph V, model G = M ∧ G.ediam = 3) ∧
      (∀ (M N : Type) [lang.Structure M] [lang.Structure N] [Nonempty M] [Nonempty N]
        [M ⊨ T] [N ⊨ T] (f : M →[lang] N), ∃ e : M ↪ₑ[lang] N, e.toHom = f) ∧
      (∃ A : lang.Theory,
        ComputablePred (axiomCodes A) ∧
        (∀ ⦃σ⦄, σ ∈ A →
          ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls) ∧
        ∀ (M : Type) [lang.Structure M], M ⊨ A ↔ M ⊨ T) ∧
      #(Quotient (iso T)) = ℵ₁ ∧
      ∀ P : Set (NatModel T), @Perfect _ (topology T) P → P.Nonempty →
        ∃ G ∈ P, ∃ H ∈ P, G ≠ H ∧ Nonempty (G.graph ≃g H.graph)

end GraphChallenge
