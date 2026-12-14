import VCSimpler.FO.FirstOrderCounterexample

/-! # Verification of the graph statement using the auxiliary construction -/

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

private theorem topology_eq (T : lang.Theory) :
    topology T = (inferInstance : TopologicalSpace (NatModel T)) := by
  apply le_antisymm
  · rw [← induced_id (t := (inferInstance : TopologicalSpace (NatModel T))),
      ← continuous_iff_le_induced]
    let := topology T
    apply NatModel.continuous_iff_adj.mpr
    have h : Continuous (coordinates (T := T)) := continuous_induced_dom
    exact fun i j => (continuous_apply j).comp ((continuous_apply i).comp h)
  · apply continuous_iff_le_induced.mp
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact NatModel.continuous_iff_adj.mp (continuous_id (X := NatModel T)) i j

private theorem iso_eq (T : lang.Theory) : iso T = NatModel.isomorphism T := by
  apply Setoid.ext
  exact fun G H => (NatModel.iso_code_iff G H).symm

theorem independent_challenge : Statement := by
  obtain ⟨T,c,s,g,h,a,q,p⟩ := VCSimpler.FO.firstOrderCounterexample
  refine ⟨T,c,s,g,h,a,?_,?_⟩
  · rw [iso_eq]
    exact q
  · rw [topology_eq]
    exact p

end GraphChallenge
