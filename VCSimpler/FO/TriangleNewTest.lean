module

public import VCSimpler.FO.TriangleRequests

/-! # Tests completed by a proposed triangle

The old tips are listed by d. The two prescribed rows are sets of indices
in that list, so membership is a finite disjunction of equalities. Only
pairs of old triangles use the graph relation for their cross edges.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Scheme

open FirstOrder FirstOrder.Language HubFormulas TrianglePattern

variable {α V : Type} {n k : ℕ}

local instance (i j : Fin k) : Decidable (Single i j) := by
  unfold Single
  infer_instance

namespace TestFormula

/-- A condition on indices selects which conjuncts are required. -/
def requireIf (p : Prop) [Decidable p] (φ : lang.Formula α) : lang.Formula α :=
  if p then φ else ⊤

private theorem realize_requireIf (G : SimpleGraph V) (w : α → V)
    (p : Prop) [Decidable p] (φ : lang.Formula α) :
    letI := model G
    (requireIf p φ).Realize w ↔ (p → φ.Realize w) := by
  by_cases h : p <;> simp [requireIf, h]

noncomputable def distinctCenters (c : Fin k → α) : lang.Formula α :=
  Formula.iInf fun j => Formula.iInf fun l =>
    requireIf (j ≠ l) (eq (c j) (c l)).not

private theorem realize_distinctCenters (G : SimpleGraph V) (w : α → V) (c : Fin k → α) :
    letI := model G
    (distinctCenters c).Realize w ↔ Function.Injective (w ∘ c) := by
  simp only [distinctCenters, Formula.realize_iInf, realize_requireIf, Formula.realize_not,
    realize_eq]
  exact Function.injective_iff_pairwise_ne.symm

/-- The same four incidences describe a pair of rows or a pair of actual
neighbourhoods. With edge predicates this is definitionally linksFormula. -/
def rowLinks (single : Prop) [Decidable single] (p q : α → lang.Formula α)
    (x y : α) : lang.Formula α :=
  let one (r s : α → lang.Formula α) (u v : α) :=
    r u ⊓ ((r v).not ⊓ ((s u).not ⊓ (s v).not))
  let two (u v : α) := p u ⊓ (q v ⊓ ((p v).not ⊓ (q u).not))
  if single then
    one p q x y ⊔ (one p q y x ⊔ (one q p x y ⊔ one q p y x))
  else two x y ⊔ two y x

private theorem realize_rowLinks (G : SimpleGraph V) (w : α → V) (single : Prop)
    [Decidable single] (p q : α → lang.Formula α) (A B : Set V) (x y : α) :
    letI := model G
    (∀ z, (p z).Realize w ↔ w z ∈ A) → (∀ z, (q z).Realize w ↔ w z ∈ B) →
      ((rowLinks single p q x y).Realize w ↔ Links single A B (w x) (w y)) := by
  intro hp hq
  by_cases h : single <;> simp [rowLinks, Links, h, hp, hq, and_comm, and_left_comm, and_assoc]

private theorem realize_oldLinks (G : SimpleGraph V) (w : α → V)
    (single : Prop) [Decidable single] (a b x y : α) :
    letI := model G
    (linksFormula single a b x y).Realize w ↔
      Links single {z | G.Adj (w a) z} {z | G.Adj (w b) z} (w x) (w y) :=
  realize_rowLinks G w single (edge a) (edge b) _ _ x y
    (realize_edge G w a) (realize_edge G w b)

/-- At an old position both tips are listed in d, and their links to the
proposed triangle are read from the two prescribed rows. -/
noncomputable def oldTriangle (d : Fin n → α) (A B : Set (Fin n))
    (single : Prop) [Decidable single] (z x y : α) : lang.Formula α :=
  inRow d Set.univ x ⊓ (inRow d Set.univ y ⊓ (T2.center z ⊓
    (triangle z x y ⊓ rowLinks single (inRow d A) (inRow d B) x y)))

private theorem realize_oldTriangle (G : SimpleGraph V) (w : α → V)
    (d : Fin n → α) (A B : Set (Fin n)) (single : Prop) [Decidable single] (z x y : α) :
    letI := model G
    (oldTriangle d A B single z x y).Realize w ↔
      w x ∈ Set.range (w ∘ d) ∧ w y ∈ Set.range (w ∘ d) ∧
      Owner G (w z) ∧ Tri G (w z) (w x) (w y) ∧
      Links single ((w ∘ d) '' A) ((w ∘ d) '' B) (w x) (w y) := by
  simp only [oldTriangle, Formula.realize_inf, realize_inRow, Set.image_univ,
    T2.realize_center, T1.realize_tri,
    realize_rowLinks G w single _ _ _ _ x y (realize_inRow G w d A) (realize_inRow G w d B)]

end TestFormula

open TestFormula

/-- A test on the ordered centers c completed by the proposed triangle
at position i. The two lists of tip witnesses are used only away from i. -/
noncomputable def newTest (o : α) (d : Fin n → α) (A B : Set (Fin n))
    {k : ℕ} (i : Fin k) (c : Fin k → α) : lang.Formula α :=
  let a (j : Fin k) : α ⊕ (Fin k ⊕ Fin k) := .inr (.inl j)
  let b (j : Fin k) : α ⊕ (Fin k ⊕ Fin k) := .inr (.inr j)
  distinctCenters c ⊓ (eq (c i) o ⊓ Formula.iExs (Fin k ⊕ Fin k)
    ((Formula.iInf fun j => requireIf (j ≠ i)
      (oldTriangle (Sum.inl ∘ d) A B (Single i j) (.inl (c j)) (a j) (b j))) ⊓
    Formula.iInf fun j => Formula.iInf fun l =>
      requireIf (j ≠ i ∧ l ≠ i ∧ j ≠ l)
        (linksFormula (Single j l) (a j) (b j) (a l) (b l))))

theorem realize_newTest (G : SimpleGraph V) (w : α → V) (o : α)
    (d : Fin n → α) (A B : Set (Fin n)) {k : ℕ} (i : Fin k) (c : Fin k → α) :
    letI := model G
    (newTest o d A B i c).Realize w ↔
      NewTest G (Set.range (w ∘ d)) ((w ∘ d) '' A) ((w ∘ d) '' B) (w o) i (w ∘ c) := by
  simp only [newTest, NewTest, Formula.realize_inf, realize_distinctCenters, realize_eq,
    Formula.realize_iExs, Formula.realize_iInf, realize_requireIf, and_imp,
    realize_oldTriangle, realize_oldLinks, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [Sum.exists_sum]

end VCSimpler.FO.TriangleGraph.Scheme
