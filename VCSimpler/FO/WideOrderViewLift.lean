module

public import VCSimpler.FO.ReadCut
public import VCSimpler.FO.WideOrderView
public import VCSimpler.FO.WideOrderViewLabel

/-! # Lifting an allowed block to a good cut over the same model

Read the order pairs from the bounded source diagram. The cut keeps the
prescribed block and the entire diagram map. The unused coordinates extend
independently to a permutation, including when the tuple has repetitions.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideOrder

open FirstOrder Survival Unsigned.System LabelRead

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {A : Laws M} {p : ℕ → M} [DecidableEq (Point A p)]
  {c : A.order.Cofinal} {hp : MarkedPath p}

/-- Lift the specified block exactly, with one unused permutation for all
coordinates. No countability hypothesis on the ambient model is needed. -/
theorem allowed_cut {n : ℕ} {a b : Fin n → M} {i : ℕ} {F G : Finset (Run p)}
    {d : BlockMatch (system c hp) (system c hp)}
    (s : Suitable A p i a F) (t : Suitable A p i b G)
    (bound : OrderBound A p i a) (allowed : Allowed p p i a b d) :
    ∃ (w : CutLift.Match M M (system c hp) (system c hp)) (u : Equiv.Perm ↥(Exceptional.unused M)),
      Good A A c c hp hp w ∧ w.block = d ∧ ∀ j, w.full u (a j) (b j) := by
  obtain ⟨m,h⟩ := allowed
  obtain ⟨e,matched⟩ := of_label A A hp hp m bound
  obtain ⟨K,block,_,_,rel⟩ := h.core_exact s t (WideOrder.Match A A e) matched
  let C : Cut A A c c hp hp e := K
  obtain ⟨u,free⟩ := m.unused_equiv (Equiv.refl _)
  refine ⟨C.view,u,⟨e,C,rfl⟩,block,fun j => ?_⟩
  by_cases hj : a j ∈ Exceptional.unused M
  · exact .inr ⟨⟨a j,hj⟩,rfl,free j hj⟩
  · exact .inl ((rel _ _).mpr ⟨coord_mem p i a j hj,m.coord j hj⟩)

end VCSimpler.FO.Auxiliary.WideOrder
