module

public import VCSimpler.FO.TriangleEffectiveRequestsChecks
public import VCSimpler.FO.TriangleEffectiveTestsGraph

/-! # Enumeration of T3 from codes of masked requests -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveRequests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open EffectiveTests
open EffectiveSearch (axiomCodes)


/-- A compiler emits an actual adjacency sentence at every input, even for
empty lists and for masks with bits outside the list. -/
def Compiles (f : Input → ℕ) : Prop :=
  ∀ n r s : ℕ, ∃ σ : lang.Sentence, σ.code = f (n,r,s) ∧
    ∀ (V : Type) (G : SimpleGraph V), Laws G →
      letI := model G
      V ⊨ σ ↔ V ⊨ Scheme.request Auxiliary.lang (n := n) (row r) (row s)

def requests (f : Input → ℕ) : lang.Theory := {σ | σ.code ∈ Set.range f}

variable {f : Input → ℕ}

theorem Compiles.codes (h : Compiles f) (x : ℕ) :
    axiomCodes (requests f) x ↔ x ∈ Set.range f := by
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    exact hσ
  · rintro ⟨⟨n,r,s⟩,rfl⟩
    obtain ⟨σ,e,_⟩ := h n r s
    exact ⟨σ,⟨_,e.symm⟩,e⟩

theorem Compiles.re (h : Compiles f) (hf : Primrec f) :
    REPred (axiomCodes (requests f)) :=
  hf.to_comp.rePred_mem_range.of_eq fun x => (h.codes x).symm

theorem Compiles.presents (h : Compiles f) : PresentsT3 (requests f) := by
  intro V G law
  let := model G
  rw [← Scheme.model_iff Auxiliary.lang G law,Theory.model_iff,Theory.model_iff]
  constructor
  · rintro m _ ⟨n,A,B,rfl⟩
    obtain ⟨r,rfl⟩ := row_surjective A
    obtain ⟨s,rfl⟩ := row_surjective B
    obtain ⟨σ,e,k⟩ := h n r s
    exact (k V G law).mp (m σ ⟨_,e.symm⟩)
  · rintro m σ ⟨⟨n,r,s⟩,e⟩
    obtain ⟨ψ,c,k⟩ := h n r s
    rw [← BoundedFormula.code_injective (c.trans e)]
    exact (k V G law).mpr (m _ ⟨n,row r,row s,rfl⟩)


end VCSimpler.FO.TriangleGraph.EffectiveRequests
