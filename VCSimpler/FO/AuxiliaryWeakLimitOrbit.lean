module

public import VCSimpler.FO.AuxiliaryWeakLimit

/-! # Finite graph diagrams isolating complete tuple types in Proposition 3.6 -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language TriangleGraph TriangleGraph.CutLift

variable {V : Type} {G : SimpleGraph V} {ι κ : Type}

open AgeProof

/-- For an injective enumeration of a finite set, the orbit witness is
a finite induced graph in the actual age. It isolates the type among all
complete types of T, even those omitted by this model. -/
theorem GraphCandidate.isolating_diagram [Nonempty V] [Countable V]
    (a : GraphCandidate G) (m : letI := HubFormulas.model G; V ⊨ graphTheory) {n : ℕ} (x : Fin n → V) (inj : Function.Injective x) :
    letI := HubFormulas.model G
    letI : V ⊨ graphTheory := m
    ∃ d : GraphAge.Diagram.Age graphTheory (Fin n), d.val.Occurs x ∧
      d.val.types graphTheory = {graphTheory.typeOf x} ∧
      ∀ y : Fin n → V, d.val.Occurs y ↔ ∃ σ : G ≃g G, ∀ i, σ (x i) = y i := by
  let := HubFormulas.model G
  have : V ⊨ graphTheory := m
  obtain ⟨d,hd⟩ := (GraphAge.weaklyHomogeneous_iff_type_diagrams G graphTheory).mp
    (a.weak_limit m).1 n x inj
  have hx := (hd x).1.mpr rfl
  have mem := (GraphAge.Diagram.mem_types graphTheory d x).mpr hx
  refine ⟨⟨d,_,mem⟩,hx,Set.eq_singleton_iff_unique_mem.mpr ⟨mem,?_⟩,
    fun y => (hd y).1.trans (hd y).2⟩
  intro p hp
  obtain ⟨N,y,rfl⟩ := graphTheory.exists_modelType_is_realized_in p
  have hy := (GraphAge.Diagram.mem_types graphTheory d y).mp hp
  have transfer (ψ : HubFormulas.lang.Formula (Fin n)) (r : ψ.Realize y) :
      ψ.Realize x := by
    let σ : HubFormulas.lang.Sentence :=
      Formula.iExs (Fin n) (Formula.relabel Sum.inr (d.formula ⊓ ψ))
    have iff (M : Type) [HubFormulas.lang.Structure M] :
        M ⊨ σ ↔ ∃ z : Fin n → M, d.Occurs z ∧ ψ.Realize z := by
      simp only [σ,Sentence.Realize,Formula.realize_iExs,Formula.realize_relabel,
        Sum.elim_comp_inr,Formula.realize_inf,d.realize_formula]
    have sat := (graphTheory_isComplete.realize_sentence_iff σ N).mp ((iff N).mpr ⟨y,hy,r⟩)
    obtain ⟨z,hz,yes⟩ := (iff V).mp (sat.realize_sentence V)
    rw [← Theory.CompleteType.formula_mem_typeOf (T := graphTheory), (hd z).1.mp hz]
    exact Theory.CompleteType.formula_mem_typeOf.mpr yes
  apply SetLike.ext
  intro θ
  rw [Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
  refine ⟨transfer _,fun h => ?_⟩
  by_contra no
  exact Formula.realize_not.mp (transfer _ (Formula.realize_not.mpr no)) h

end VCSimpler.FO.Auxiliary.PrimeModel
