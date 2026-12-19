module

public import VCSimpler.FO.TriangleRelations
public import VCSimpler.FO.TriangleAxioms

/-! # Adjacency formulas for relation symbols and their negations -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure HubFormulas

namespace T2

variable {V α : Type} {n : ℕ}

noncomputable def center (x : α) : lang.Formula α :=
  Formula.iExs (Fin 4) (T1.ownerMatrix (.inl x) (.inr 0) (.inr 1) (.inr 2) (.inr 3))

theorem realize_center (G : SimpleGraph V) (w : α → V) (x : α) :
    letI := model G
    (center x).Realize w ↔ Owner G (w x) := by
  let := model G
  rw [center, Formula.realize_iExs]
  simp only [T1.realize_ownerMatrix,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨z,h⟩ => ⟨z 0,z 1,z 2,z 3,h⟩,
    fun ⟨a,b,c,d,h⟩ => ⟨![a,b,c,d],h⟩⟩

local instance : Finite (TestIndices.Pattern n) := by
  unfold TestIndices.Pattern
  infer_instance

/-- The proposed first-occurrence map must induce exactly the equalities of
the given tuple. No assumption on the entries of an input tuple is needed. -/
noncomputable def guard (p : TestIndices.Pattern n) : lang.Formula (Fin n) :=
  Formula.iInf fun i => Formula.iInf fun j =>
    if p.first i = p.first j then eq i j else (eq i j).not

theorem realize_guard (G : SimpleGraph V) (w : Fin n → V) (p : TestIndices.Pattern n) :
    letI := model G
    (guard p).Realize w ↔ p = TestIndices.pattern w := by
  let := model G
  have h : (guard p).Realize w ↔ ∀ i j, p.first i = p.first j ↔ w i = w j := by
    unfold guard
    simp only [Formula.realize_iInf]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases he : p.first i = p.first j <;> simp [he,realize_eq]
  rw [h]
  constructor
  · intro ha
    apply Subtype.ext
    funext i
    exact le_antisymm
      (le_trans ((ha i _).mpr (TestIndices.firstIndex_spec w i).1.symm).le (p.first_le _))
      ((TestIndices.firstIndex_spec w i).2 _ ((ha _ i).mp (p.first_first i)))
  · rintro rfl
    exact TestIndices.firstIndex_eq_iff w

variable {L : Language.{0,0}} [∀ n, Encodable (L.Relations n)]

noncomputable def literal (R : L.Relations n) (s : Bool) : lang.Formula (Fin n) :=
  Formula.iSup fun p : TestIndices.Pattern n =>
    guard p ⊓ Formula.relabel p.position
      (test (TestIndices.Atom.mk n R s p).arity_le_size)

theorem realize_literal (G : SimpleGraph V) (R : L.Relations n) (s : Bool) (w : Fin n → V) :
    letI := model G
    (literal R s).Realize w ↔
      (test (TestIndices.Atom.ofTuple R s w).arity_le_size).Realize (TestIndices.arguments w) := by
  let := model G
  simp only [literal, Formula.realize_iSup, Formula.realize_inf, realize_guard,
    Formula.realize_relabel]
  constructor
  · rintro ⟨p,rfl,h⟩
    exact h
  · exact fun h => ⟨_,rfl,h⟩

variable {X : Type} [L.Structure X] {G : SimpleGraph V} {u : X → V}

theorem read [Infinite X] (p : Presents G u (reports L X))
    (R : L.Relations n) (s : Bool) (x : Fin n → X) :
    letI := model G
    (literal R s).Realize (u ∘ x) ↔ (RelMap R x ↔ s = true) := by
  let := model G
  rw [realize_literal]
  unfold TestIndices.Atom.ofTuple TestIndices.arguments
  rw [TestIndices.pattern_map x p.inj]
  exact p.read_tuple R s x

/-- Exactly one of the two tests must succeed on any tuple of centers. -/
noncomputable def exclusive (R : L.Relations n) : lang.Sentence :=
  BoundedFormula.alls (BoundedFormula.relabel Sum.inr
    ((Formula.iInf fun i => center i).imp ((literal R true).iff (literal R false).not)))

theorem realize_exclusive (G : SimpleGraph V) (R : L.Relations n) :
    letI := model G
    V ⊨ exclusive R ↔ ∀ w : Fin n → V, (∀ i, Owner G (w i)) →
      ((literal R true).Realize w ↔ ¬(literal R false).Realize w) := by
  let := model G
  rw [exclusive, Sentence.Realize, BoundedFormula.realize_alls]
  exact forall_congr' fun w => by
    rw [Formula.realize_relabel_sumInr, Formula.realize_imp, Formula.realize_iInf,
      Formula.realize_iff, Formula.realize_not]
    simp only [realize_center]

theorem exclusive_of_presents [Infinite X] (p : Presents G u (reports L X))
    (R : L.Relations n) :
    letI := model G
    V ⊨ exclusive R := by
  let := model G
  rw [realize_exclusive]
  intro w own
  choose x hx using fun i => (p.owner _).mp (own i)
  rw [show w = u ∘ x from funext hx, read p, read p]
  simp

end T2

end VCSimpler.FO.TriangleGraph
