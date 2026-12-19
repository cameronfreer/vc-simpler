module

public import VCSimpler.FO.WideOrderCut
public import VCSimpler.FO.InitialCutOrderBound

/-! # From a pointed finite diagram to a partial order match

The level can be chosen before the target path, tuple or diagram match.
Only the source order needs to be cofinal for this choice.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideOrder

open FirstOrder

variable {M N α : Type} [lang.Structure M] [lang.Structure N] [Finite α]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  {i : ℕ} {a : α → M} {b : α → N}

/-- The bounded pointed diagram by itself determines a wide match. -/
theorem of_label (A : Laws M) (B : Laws N) (hp : MarkedPath p) (hq : MarkedPath q)
    (m : LabelRead.Match p q i a b) (low : LabelRead.OrderBound A p i a) :
    ∃ e : WideOrder A.order B.order,
      Match A B e i (LabelRead.generated p i a) m.map := by
  have cl := LabelRead.generated_closed A p i a
  obtain ⟨e,agree⟩ := ofDiagram A.order B.order (LabelRead.generated_finite A p i a)
    cl m.diagram_match low
  let z : LabelRead.generated p i a := ⟨p i,LabelRead.last_mem _ _ _⟩
  have nf : Near i (m.map z) := (show m.map z = q i from m.last).symm ▸ hq.near B.marks i
  exact ⟨e,of_near A B cl m.diagram_match agree z (hp.near A.marks i) nf⟩

/-- A single source bound works for all subsequent finite diagram matches. -/
theorem eventually_of_label (co : A.order.Cofinal) (hp : MarkedPath p) (a : α → M) :
    ∃ k, ∀ i ≥ k, ∀ {N : Type} [lang.Structure N] (B : Laws N) {q : ℕ → N}
      (_hq : MarkedPath q) {b : α → N} (m : LabelRead.Match p q i a b),
      ∃ e : WideOrder A.order B.order,
        Match A B e i (LabelRead.generated p i a) m.map := by
  classical
  obtain ⟨_,_,k,late⟩ := LabelRead.eventually_suitable_orderBound co hp a
  exact ⟨k,fun i hi _ _ B _ hq _ m => of_label A B hp hq m (late i hi).2⟩

end VCSimpler.FO.Auxiliary.WideOrder
