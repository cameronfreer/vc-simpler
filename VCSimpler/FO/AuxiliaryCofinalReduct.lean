module

public import VCSimpler.FO.AuxiliaryCofinal
public import VCSimpler.FO.AuxiliaryMarking

/-! # A countable cofinal model of the unmarked theory

The unmarked theory does not constrain the mark symbols. We can make
all of them empty without changing any sort, order value or extension
request.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

namespace Construction

variable {M : Type} [lang.Structure M]

theorem ReductLaws.satisfies (L : ReductLaws M) : M ⊨ reductTheory := by
  simp only [reductTheory, Theory.model_union_iff, model_order_iff, model_node_iff,
    model_weight_iff, model_rowTyping_iff, model_table_iff, model_map_iff,
    model_mapWeight_iff, model_mapBlock_iff, model_legalExtension_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨L.order,L.nodes⟩,L.weights⟩,L.typing⟩,L.tables⟩,L.maps⟩,
    L.mapWeights⟩,L.blocks⟩,L.extend⟩,(Theory.model_iff _).mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  exact (realize_nodeExists i).mpr (L.populated i)

namespace Paint

variable (C : ℕ → M → Prop) (L : ReductLaws M)

include L in
theorem reduct : @ReductLaws M (model C) :=
  @ReductLaws.mk M (model C) (order C L) (nodes C L) (weights C L)
    (typing C L) (tables C L) (maps C L) (mapWeights C L)
    (blocks C L) (extension C L) (fun i => (L.populated i).imp fun x hx =>
      (sort C (.nodes i) x).mpr hx)

theorem reduct_cofinal (h : L.order.Cofinal) :
    @OrderLaws.Cofinal M (model C) (order C L) := by
  intro x hx
  obtain ⟨i,hi⟩ := h x ((sort C .order x).mp hx)
  have eq : @OrderLaws.value M (model C) (order C L) i = L.order.value i :=
    (L.order.threshold_iff i _).mp
      ((threshold C i _).mp (@OrderLaws.threshold_value M (model C) (order C L) i))
  exact ⟨i,by rw [eq]; exact hi⟩

end Paint
end Construction

open Construction

/-- The model of the unmarked theory can be chosen with empty marks,
cofinal thresholds and no elements outside the named sorts. -/
theorem cofinal_reduct :
    ∃ _ : lang.Structure ℕ, ∃ L : ReductLaws ℕ, ℕ ⊨ reductTheory ∧ L.order.Cofinal ∧
      (∀ x : ℕ, ∃ s, InSort s x) ∧ ∀ i (x : ℕ), ¬ Marked i x := by
  obtain ⟨str,A,co,named⟩ := cofinal_model_named
  have D : ReductLaws ℕ :=
    ⟨A.order,A.nodes,A.weights,A.typing,A.tables,A.maps,A.mapWeights,A.blocks,A.extend,
      fun i => (A.marks.nonempty i).imp fun _ m => A.marks.typed _ _ m⟩
  let C : ℕ → ℕ → Prop := fun _ _ => False
  exact ⟨Paint.model C,Paint.reduct C D,
    @ReductLaws.satisfies ℕ (Paint.model C) (Paint.reduct C D),
    Paint.reduct_cofinal C D co,fun x => (named x).imp fun s h => (Paint.sort C s x).mpr h,
    fun i x => (Paint.marked C i x).mp⟩

end VCSimpler.FO.Auxiliary
