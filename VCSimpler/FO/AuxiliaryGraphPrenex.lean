module

public import VCSimpler.FO.AuxiliaryAxioms
public import VCSimpler.FO.TriangleSchemePrenex

/-! # A universal-existential axiomatization of the auxiliary graph theory -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

/-- Keep simplicity and T1, and use the prenex versions of T2 and T3. -/
noncomputable def prenexGraphTheory : HubFormulas.lang.Theory :=
  TriangleGraph.prenexTheory theory

theorem prenexGraphTheory_forall_exists {σ : HubFormulas.lang.Sentence}
    (h : σ ∈ prenexGraphTheory) :
    ∃ k, ∃ ψ : HubFormulas.lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls :=
  TriangleGraph.prenexTheory_forall_exists theory h

theorem prenexGraphTheory_iff (M : Type*) [HubFormulas.lang.Structure M] :
    M ⊨ prenexGraphTheory ↔ M ⊨ graphTheory :=
  TriangleGraph.prenexTheory_iff theory theory_forall_exists M

/-- The graph theory of S1 through S5 has an equivalent theory whose
sentences are universal closures of existential formulas. -/
theorem graphTheory_has_forall_exists :
    ∃ T : HubFormulas.lang.Theory,
      (∀ ⦃σ⦄, σ ∈ T →
        ∃ k, ∃ ψ : HubFormulas.lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls) ∧
      ∀ (M : Type*) [HubFormulas.lang.Structure M], M ⊨ T ↔ M ⊨ graphTheory :=
  ⟨prenexGraphTheory, fun _ h => prenexGraphTheory_forall_exists h,
    fun M _ => prenexGraphTheory_iff M⟩

end VCSimpler.FO.Auxiliary
