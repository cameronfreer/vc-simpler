module

public import VCSimpler.FO.AuxiliarySmallRealize
public import VCSimpler.FO.AuxiliaryGraphHeight

/-! # The upper bound type in both languages

The graph formulas require that the witness be a center. The
interpretation of the strict inequalities then takes place on the
actual subtype of centers, with the structure decoded from the graph.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Smallness

open FirstOrder FirstOrder.Language TriangleGraph

variable {M V : Type}

/-- A unary formula asserting that its argument is strictly above tᵢ. -/
noncomputable def above (i : ℕ) : lang.Formula Unit :=
  Formula.iExs Unit
    ((thresholdSymbol i).formula₁ (.var (.inr ())) ⊓
      ltSymbol.formula₂ (.var (.inr ())) (.var (.inl ())))

theorem realize_above [lang.Structure M] (ord : OrderLaws M) (x : M) (i : ℕ) :
    (above i).Realize (fun _ => x) ↔ Below (ord.value i) x := by
  simp only [above,Formula.realize_iExs,Formula.realize_inf,Formula.realize_rel₁,
    Formula.realize_rel₂,Term.realize_var,Sum.elim_inr,Sum.elim_inl]
  change (∃ w : Unit → M, Threshold i (w ()) ∧ Below (w ()) x) ↔ _
  constructor
  · rintro ⟨w,t,h⟩
    rwa [(ord.threshold_iff i _).mp t] at h
  · exact fun h => ⟨fun _ => ord.value i,ord.threshold_value _,h⟩

theorem not_cofinal [lang.Structure M] (ord : OrderLaws M) {x : M}
    (high : ∀ i, (above i).Realize (fun _ => x)) : ¬ ord.Cofinal := by
  have lt (i : ℕ) := (realize_above ord x i).mp (high i)
  intro co
  obtain ⟨i,hi⟩ := co x (ord.typed _ _ (lt 0)).2
  exact hi (lt i)

theorem auxiliary_bounds : Bounds theory above := by
  intro M _ sat
  let o := ((model_iff M).mp sat).order
  exact ⟨o.value,o.value_injective,fun i j lt =>
    (realize_above o _ i).mpr (o.value_lt lt)⟩

/-- Read the upper bound predicate in the language of adjacency. -/
noncomputable def graphAbove (i : ℕ) : HubFormulas.lang.Formula Unit :=
  T2.center () ⊓ Formula.relabel (Sum.elim id Fin.elim0) (T2.translate (above i))

theorem realize_graphAbove (G : SimpleGraph V) (x : {a // Owner G a}) (i : ℕ) :
    letI := HubFormulas.model G
    letI := T2.decode lang G
    (graphAbove i).Realize (fun _ => x.val) ↔ (above i).Realize (fun _ => x) := by
  let := HubFormulas.model G
  let := T2.decode lang G
  rw [graphAbove,Formula.realize_inf,T2.realize_center,and_iff_right x.property,
    Formula.realize_relabel]
  have own (a : V) : Owner G a ↔ ∃ y : {a // Owner G a}, a = y.val :=
    ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,fun ⟨y,e⟩ => e.symm ▸ y.property⟩
  refine (Iff.of_eq ?_).trans (T2.realize_translate Subtype.val_injective own
    (fun _ _ => Iff.rfl) (above i) (fun _ => x) default)
  apply congrArg (T2.translate (above i)).Realize
  funext a
  rcases a with u | z
  · rfl
  · exact Fin.elim0 z

theorem graph_bounds : Bounds graphTheory graphAbove := by
  intro V str sat
  obtain ⟨G,e,h,_⟩ := TriangleGraph.models_are_graphs theory V sat
  subst str
  let := T2.decode lang G
  obtain ⟨f,inj,lt⟩ := auxiliary_bounds _ h
  exact ⟨Subtype.val ∘ f,Subtype.val_injective.comp inj,fun i j ij =>
    (realize_graphAbove G (f j) i).mpr (lt i j ij)⟩

/-- The countable family of graph formulas picks out precisely the
case of a noncofinal threshold sequence in the decoded order. -/
theorem graph_bounded_iff (G : SimpleGraph V) :
    letI := HubFormulas.model G
    letI := T2.decode lang G
    ∀ ord : OrderLaws {a // Owner G a},
      (∃ x : V, ∀ i, (graphAbove i).Realize (fun _ => x)) ↔ ¬ ord.Cofinal := by
  let := HubFormulas.model G
  let := T2.decode lang G
  intro ord
  constructor
  · rintro ⟨x,high⟩
    have own : Owner G x := (T2.realize_center G (fun _ : Unit => x) ()).mp
      (Formula.realize_inf.mp (high 0)).1
    let y : {z // Owner G z} := ⟨x,own⟩
    exact not_cofinal ord (x := y) (fun i => (realize_graphAbove G y i).mp (high i))
  · intro bad
    unfold OrderLaws.Cofinal at bad
    push Not at bad
    obtain ⟨x,_,hx⟩ := bad
    exact ⟨x.val,fun i => (realize_graphAbove G x i).mpr
      ((realize_above ord x i).mpr (hx i))⟩

/-- A common upper bound in a graph excludes every system height.
This implication only uses the order laws supplied by the height. -/
theorem no_height (G : SimpleGraph V) (x : V) :
    letI := HubFormulas.model G
    (∀ i, (graphAbove i).Realize (fun _ => x)) → ¬ ∃ ξ, GraphHeight G ξ := by
  let := HubFormulas.model G
  let := T2.decode lang G
  rintro high ⟨ξ,A,co,_⟩
  exact (graph_bounded_iff G A.order).mp ⟨x,high⟩ co

end VCSimpler.FO.Auxiliary.Smallness
