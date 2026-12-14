module

public import VCSimpler.FO.AuxiliaryIsolatedOrbit
public import VCSimpler.FO.AuxiliarySmall
public import VCSimpler.FO.AuxiliaryConsistency

/-! # Isolation of the level-one edge type (Proposition 3.8)

A single orbit in one model of a complete theory suffices. This avoids
any assumption of transitivity in a model with a cofinal marked path.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Rado

open FirstOrder FirstOrder.Language

/-- A nonempty definable orbit in one model isolates a complete type
over the empty set, including among types omitted by that model. -/
theorem isolated_of_orbit {L : Language.{0,0}} {T : L.Theory} (complete : T.IsComplete)
    {M : Type} [L.Structure M] [M ⊨ T] [Nonempty M] (φ : L.Formula Unit)
    (v : Unit → M) (hv : φ.Realize v)
    (orbit : ∀ w : Unit → M, φ.Realize w → ∃ F : M ≃[L] M, F ∘ w = v) :
    ∃! p : T.CompleteType Unit, Formula.equivSentence φ ∈ p := by
  refine ⟨T.typeOf v,Theory.CompleteType.formula_mem_typeOf.mpr hv,?_⟩
  intro p hp
  obtain ⟨N,w,rfl⟩ := T.exists_modelType_is_realized_in p
  have hw : φ.Realize w := Theory.CompleteType.formula_mem_typeOf.mp hp
  have send (ψ : L.Formula Unit) (h : ψ.Realize w) : ψ.Realize v := by
    let σ : L.Sentence := Formula.iExs Unit (Formula.relabel Sum.inr (φ ⊓ ψ))
    have test (A : Type) [L.Structure A] :
        A ⊨ σ ↔ ∃ u : Unit → A, φ.Realize u ∧ ψ.Realize u := by
      unfold σ
      rw [Sentence.Realize,Formula.realize_iExs]
      exact exists_congr fun _ => Formula.realize_relabel.trans Formula.realize_inf
    have sat := (complete.realize_sentence_iff σ N).mp ((test N).mpr ⟨w,hw,h⟩)
    obtain ⟨u,hu,yes⟩ := (test M).mp ((complete.realize_sentence_iff σ M).mpr sat)
    obtain ⟨F,eq⟩ := orbit u hu
    rw [← eq]
    exact (StrongHomClass.realize_formula F ψ (v := u)).mpr yes
  apply SetLike.ext
  intro θ
  rw [Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
  refine ⟨send _,fun h => ?_⟩
  by_contra bad
  exact (Formula.realize_not.mp (send _ (Formula.realize_not.mpr bad))) h

/-- The single free variable denotes a level-one edge. -/
noncomputable def edgeFormula : lang.Formula Unit :=
  Formula.iExs Unit ((thresholdSymbol 1).formula₁ (.var (.inr ())) ⊓
    MatchesRow 1 (fun _ _ => .inl ()) (.inr ()) (.inr ()))

variable {M N : Type} [lang.Structure M] [lang.Structure N]

theorem realize_edgeFormula (v : Unit → M) : edgeFormula.Realize v ↔ E (v ()) := by
  simp only [edgeFormula,Formula.realize_iExs,Formula.realize_inf,Formula.realize_rel₁,
    Term.realize_var,realize_matchesRow,Sum.elim_inr]
  exact ⟨fun ⟨w,h⟩ => ⟨w (),h⟩,fun ⟨x,h⟩ => ⟨fun _ => x,h⟩⟩

theorem exists_edge (L : Laws M) : ∃ x : M, E x := by
  obtain ⟨z,e,_⟩ := prescribe L Set.finite_empty (by simp) id (by simp)
  exact ⟨z,e⟩

/-- Proposition 3.8 in S. The basic open set defined by E is a singleton. -/
theorem isolated :
    ∃! p : theory.CompleteType Unit, Formula.equivSentence edgeFormula ∈ p := by
  obtain ⟨A⟩ := auxiliary_satisfiable
  obtain ⟨B,cnt,_,bad⟩ := Smallness.auxiliary_realization
    (theory.typeOf (fun _ : Unit => (Classical.arbitrary A)))
  let := cnt
  let L := (model_iff B).mp B.is_model
  obtain ⟨x,hx⟩ := exists_edge L
  apply isolated_of_orbit theory_isComplete edgeFormula (fun _ => x)
    ((realize_edgeFormula _).mpr hx)
  intro w hw
  obtain ⟨F,eq⟩ := automorphism L bad ((realize_edgeFormula _).mp hw) hx
  exact ⟨F,funext fun u => by cases u; exact eq⟩

/-- Every two such points, even in different S-models, have the same type. -/
theorem type_eq [Nonempty M] [Nonempty N] [M ⊨ theory] [N ⊨ theory]
    {x : M} {y : N} (hx : E x) (hy : E y) :
    theory.typeOf (fun _ : Unit => x) = theory.typeOf (fun _ : Unit => y) :=
  isolated.unique (Theory.CompleteType.formula_mem_typeOf.mpr ((realize_edgeFormula _).mpr hx))
    (Theory.CompleteType.formula_mem_typeOf.mpr ((realize_edgeFormula _).mpr hy))

/-- The weight comparison for two points of E. -/
noncomputable def adjFormula : lang.Formula (Fin 2) :=
  (Term.equal (.var 0) (.var 1)).not ⊓
    Formula.iExs (Fin 2) (MapWeightClause.weight 0 (.inl 0) (.inl 1) (.inr 0) ⊓
      ((thresholdSymbol 2).formula₁ (.var (.inr 1)) ⊓
        (Term.equal (.var (.inr 0)) (.var (.inr 1)) ⊔
          MapWeightClause.below (.inr 0) (.inr 1))))

theorem realize_adjFormula (v : Fin 2 → M) :
    adjFormula.Realize v ↔ Adj (v 0) (v 1) := by
  simp only [adjFormula,Formula.realize_inf,Formula.realize_not,Formula.realize_equal,
    Formula.realize_iExs,MapWeightClause.realize_weight,Formula.realize_rel₁,Formula.realize_sup,
    MapWeightClause.below,Formula.realize_rel₂,Term.realize_var,Sum.elim_inl,Sum.elim_inr]
  refine and_congr Iff.rfl ?_
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,h⟩,fun ⟨u,t,h⟩ => ⟨![u,t],h⟩⟩

/-- The extension property expressed using the two formulas in an S-model. -/
theorem extension_S (sat : M ⊨ theory)
    (U W : Set M) (hu : U.Finite) (hw : W.Finite) (dis : Disjoint U W)
    (edges : ∀ x ∈ U ∪ W, edgeFormula.Realize (fun _ => x)) :
    ∃ z, edgeFormula.Realize (fun _ => z) ∧ z ∉ U ∪ W ∧
      (∀ x ∈ U, adjFormula.Realize ![z,x]) ∧ ∀ x ∈ W, ¬ adjFormula.Realize ![z,x] := by
  obtain ⟨z,hz,fresh,yes,no⟩ := extension ((model_iff M).mp sat) U W hu hw dis
    (fun x hx => (realize_edgeFormula _).mp (edges x hx))
  exact ⟨z,(realize_edgeFormula _).mpr hz,fresh,
    fun x hx => (realize_adjFormula _).mpr (yes x hx),
    fun x hx => (realize_adjFormula _).not.mpr (no x hx)⟩

end VCSimpler.FO.Auxiliary.Rado
