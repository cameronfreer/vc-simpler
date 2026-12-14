module

public import VCSimpler.FO.AuxiliaryIsolated

/-! # Interpreting the isolated type and its Rado graph in adjacency

The unary formula includes the center test. The binary formula is
interpreted on pairs from this definable domain. Lifting automorphisms
of a bounded model handles all formulas in the graph language.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Rado

open FirstOrder FirstOrder.Language TriangleGraph

variable {M V α : Type}

noncomputable def onCenters (φ : lang.Formula α) : HubFormulas.lang.Formula α :=
  Formula.relabel (Sum.elim id Fin.elim0) (T2.translate φ)

theorem realize_onCenters (G : SimpleGraph V) (φ : lang.Formula α)
    (v : α → {x // Owner G x}) :
    letI := HubFormulas.model G
    letI := T2.decode lang G
    (onCenters φ).Realize (Subtype.val ∘ v) ↔ φ.Realize v := by
  let := HubFormulas.model G
  let := T2.decode lang G
  rw [onCenters,Formula.realize_relabel]
  have own (a : V) : Owner G a ↔ ∃ y : {x // Owner G x}, a = y.val :=
    ⟨fun h => ⟨⟨a,h⟩,rfl⟩,fun ⟨x,e⟩ => e.symm ▸ x.property⟩
  refine (Iff.of_eq ?_).trans (T2.realize_translate Subtype.val_injective own
    (fun _ _ => Iff.rfl) φ v default)
  apply congrArg (T2.translate φ).Realize
  funext a
  rcases a with x|i
  · rfl
  · exact Fin.elim0 i

/-- The domain in T. -/
noncomputable def graphEdge : HubFormulas.lang.Formula Unit :=
  T2.center () ⊓ onCenters edgeFormula

/-- The binary relation in T, restricted to the domain of `graphEdge`. -/
noncomputable def graphAdj : HubFormulas.lang.Formula (Fin 2) :=
  onCenters adjFormula

theorem realize_graphEdge (G : SimpleGraph V) (v : Unit → V) :
    letI := HubFormulas.model G
    letI := T2.decode lang G
    graphEdge.Realize v ↔ ∃ x : {x // Owner G x}, x.val = v () ∧ E x := by
  let := HubFormulas.model G
  let := T2.decode lang G
  rw [graphEdge,Formula.realize_inf,T2.realize_center]
  have aux (x : {x // Owner G x}) (eq : x.val = v ()) :
      (onCenters edgeFormula).Realize v ↔ E x := by
    rw [show v = Subtype.val ∘ (fun _ : Unit => x) from funext fun i => by cases i; exact eq.symm,
      realize_onCenters G,realize_edgeFormula]
  constructor
  · rintro ⟨h,w⟩
    exact ⟨⟨_,h⟩,rfl,(aux ⟨_,h⟩ rfl).mp w⟩
  · rintro ⟨x,e,h⟩
    exact ⟨e ▸ x.property,(aux x e).mpr h⟩

theorem realize_graphAdj (G : SimpleGraph V) (x y : {a // Owner G a}) :
    letI := HubFormulas.model G
    letI := T2.decode lang G
    graphAdj.Realize ![x.val,y.val] ↔ Adj x y := by
  let := HubFormulas.model G
  let := T2.decode lang G
  have eq : ![x.val,y.val] = Subtype.val ∘ ![x,y] := by funext i; fin_cases i <;> rfl
  rw [eq,graphAdj,realize_onCenters G,realize_adjFormula]
  rfl

/-- The extension property in the pure graph language, over arbitrary
finite disjoint sets in the interpreted domain. -/
theorem extension_T [I : HubFormulas.lang.Structure V] (sat : V ⊨ graphTheory)
    (U W : Set V) (hu : U.Finite) (hw : W.Finite) (dis : Disjoint U W)
    (edges : ∀ x ∈ U ∪ W, graphEdge.Realize (fun _ => x)) :
    ∃ z, graphEdge.Realize (fun _ => z) ∧ z ∉ U ∪ W ∧
      (∀ x ∈ U, graphAdj.Realize ![z,x]) ∧ ∀ x ∈ W, ¬ graphAdj.Realize ![z,x] := by
  obtain ⟨G,eq,h,_⟩ := TriangleGraph.models_are_graphs theory V sat
  subst I
  let := T2.decode lang G
  let X := {x // Owner G x}
  let a : Set X := Subtype.val ⁻¹' U
  let b : Set X := Subtype.val ⁻¹' W
  have di : Disjoint a b := Set.disjoint_left.mpr fun _ u w => Set.disjoint_left.mp dis u w
  have hit (x) (hx : x ∈ U ∪ W) : ∃ y : X, y.val = x ∧ E y :=
    (realize_graphEdge G _).mp (edges _ hx)
  have src (x : X) (hx : x ∈ a ∪ b) : E x := by
    obtain ⟨y,e,t⟩ := hit x.val hx
    exact Subtype.ext e ▸ t
  obtain ⟨z,ez,fresh,yes,no⟩ := extension ((model_iff _).mp h) a b
    (hu.preimage Subtype.val_injective.injOn) (hw.preimage Subtype.val_injective.injOn) di src
  refine ⟨z.val,(realize_graphEdge G _).mpr ⟨z,rfl,ez⟩,fresh,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl,_⟩ := hit x (.inl hx)
    exact (realize_graphAdj G z y).mpr (yes y hx)
  · intro x hx
    obtain ⟨y,rfl,_⟩ := hit x (.inr hx)
    exact (realize_graphAdj G z y).not.mpr (no y hx)

/-- The complete type here uses every adjacency formula, including
formulas with quantifiers over tips. -/
theorem isolated_T :
    ∃! p : graphTheory.CompleteType Unit, Formula.equivSentence graphEdge ∈ p := by
  obtain ⟨A⟩ := graph_satisfiable
  obtain ⟨G,_,high⟩ := Smallness.graph_realization
    (graphTheory.typeOf (fun _ : Unit => Classical.arbitrary A))
  let := HubFormulas.model G.graph
  let := T2.decode lang G.graph
  have sat : ℕ ⊨ graphTheory := G.satisfies
  obtain ⟨h,pres⟩ := TriangleGraph.decode_model theory G.graph sat
  let L := (model_iff _).mp h
  have bad := (Smallness.graph_bounded_iff G.graph L.order).mp high
  obtain ⟨x,hx⟩ := exists_edge L
  apply isolated_of_orbit graphTheory_isComplete graphEdge (fun _ => x.val)
    ((realize_graphEdge G.graph _).mpr ⟨x,rfl,hx⟩)
  intro w hw
  obtain ⟨y,eq,hy⟩ := (realize_graphEdge G.graph w).mp hw
  obtain ⟨f,ef⟩ := automorphism L bad hy hx
  obtain ⟨F,old⟩ := pres.lift_structure pres f
  let g : ℕ ≃[HubFormulas.lang] ℕ := {
    toEquiv := F.toEquiv
    map_fun' := fun {_} a => nomatch a
    map_rel' := by intro n R v; cases R; exact F.map_rel_iff }
  refine ⟨g,funext fun i => ?_⟩
  cases i
  change F (w ()) = x.val
  rw [← eq,old,ef]

/-- Any two interpreted edges have the same type in the pure graph language. -/
theorem type_eq_T [HubFormulas.lang.Structure M] [HubFormulas.lang.Structure V]
    [Nonempty M] [Nonempty V] [M ⊨ graphTheory] [V ⊨ graphTheory]
    {x : M} {y : V} (hx : graphEdge.Realize (fun _ => x))
    (hy : graphEdge.Realize (fun _ => y)) :
    graphTheory.typeOf (fun _ : Unit => x) = graphTheory.typeOf (fun _ : Unit => y) :=
  isolated_T.unique (Theory.CompleteType.formula_mem_typeOf.mpr hx)
    (Theory.CompleteType.formula_mem_typeOf.mpr hy)

end VCSimpler.FO.Auxiliary.Rado
