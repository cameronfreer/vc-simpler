module

public import VCSimpler.FO.AuxiliaryContinuousReduction
public import VCSimpler.FO.AuxiliaryPositive
import VCSimpler.FO.TriangleInterpretation

/-! # Truth with parameters is locally constant in the atomic topology

For T, both answers to any fixed formula have existential witnesses.
For S, pull back the corresponding clopen set along the graph presentation.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph

variable {α : Type} {n : ℕ}

private theorem open_graph_realize (φ : HubFormulas.lang.BoundedFormula α n)
    (v : α → ℕ) (w : Fin n → ℕ) :
    IsOpen {G : NatModel graphTheory | letI := HubFormulas.model G.graph; φ.Realize v w} := by
  obtain ⟨ψ,_,ex,eq⟩ := graphTheory_positive_bounded φ
  have h := (ex.isOpen_setOf_realize v w).preimage
    (NatModel.code_embedding (T := graphTheory)).continuous
  convert h using 1
  ext G
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  let := HubFormulas.model G.graph
  have : ℕ ⊨ graphTheory := G.satisfies
  rw [NatModel.decode_code]
  exact eq.realize_bd_iff

/-- Fix any tuple of graph vertices. The models satisfying a given formula
at that tuple form a clopen subset of the space of T-models. -/
theorem isClopen_graph_realize (φ : HubFormulas.lang.BoundedFormula α n)
    (v : α → ℕ) (w : Fin n → ℕ) :
    IsClopen {G : NatModel graphTheory | letI := HubFormulas.model G.graph; φ.Realize v w} := by
  refine ⟨isOpen_compl_iff.mp ?_, open_graph_realize φ v w⟩
  simpa only [BoundedFormula.realize_not, Set.compl_ofPred] using open_graph_realize φ.not v w

/-- The analogous assertion for auxiliary models with their atomic topology. -/
theorem isClopen_auxiliary_realize (φ : lang.BoundedFormula α n)
    (v : α → ℕ) (w : Fin n → ℕ) :
    IsClopen {M : SModel | letI := M.val.toStructure; φ.Realize v w} := by
  have h := (isClopen_graph_realize (T2.translate φ)
    (centerNumber ∘ Sum.elim v w) (@default (Fin 0 → ℕ) Unique.instInhabited)).preimage
      continuous_graphReduction
  convert h using 1
  ext M
  let := M.val.toStructure
  have p := graphOfConfiguration_presents M.val
  exact (T2.realize_translate (L := lang) p.inj p.owner
    (fun R x => (T2.read p R true x).trans (iff_true_right rfl)) φ v w).symm

end VCSimpler.FO.Auxiliary
