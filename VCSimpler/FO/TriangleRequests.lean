module

public import VCSimpler.FO.TriangleLiterals

/-! # Finite requests for a new triangle

The old tips are given by a list which may repeat vertices. The two rows
select sets of values of that list. The condition on new tests is separate.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Scheme

open FirstOrder FirstOrder.Language HubFormulas

variable {α V : Type} {n : ℕ} (G : SimpleGraph V) (w : α → V)
  (o : α) (d : Fin n → α) (A B : Set (Fin n))

/-- Membership in the image of a row, including all aliases of its entries. -/
noncomputable def inRow (d : Fin n → α) (A : Set (Fin n)) (x : α) : lang.Formula α :=
  Formula.iSup fun i : A => eq (d i) x

theorem realize_inRow (d : Fin n → α) (A : Set (Fin n)) (x : α) :
    letI := model G
    (inRow d A x).Realize w ↔ w x ∈ (w ∘ d) '' A := by
  simp only [inRow, Formula.realize_iSup, realize_eq, Subtype.exists, exists_prop,
    Set.mem_image, Function.comp_apply]

private theorem any_qf {β : Type} [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iSup f).IsQF := by
  let _ := Fintype.ofFinite β
  suffices aux : ∀ l : List β, ((l.map f).foldr (· ⊔ ·) ⊥).IsQF from aux _
  intro l
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons i l ih => exact (h i).sup ih

theorem inRow_qf (d : Fin n → α) (A : Set (Fin n)) (x : α) : (inRow d A x).IsQF :=
  any_qf fun _ => eq_qf ..

noncomputable def independentRow (d : Fin n → α) (A : Set (Fin n)) : lang.Formula α :=
  Formula.iInf fun i : A => Formula.iInf fun j : A => (edge (d i) (d j)).not

theorem realize_independentRow :
    letI := model G
    (independentRow d A).Realize w ↔ Independent G ((w ∘ d) '' A) := by
  simp only [independentRow, Formula.realize_iInf, Formula.realize_not, realize_edge]
  constructor
  · rintro h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact h ⟨i, hi⟩ ⟨j, hj⟩
  · intro h i j
    exact h ⟨i, i.property, rfl⟩ ⟨j, j.property, rfl⟩

/-- The new adjacencies preserve triangle-freeness and leave pairs at o blank. -/
noncomputable def rows (o : α) (d : Fin n → α) (A B : Set (Fin n)) : lang.Formula α :=
  independentRow d A ⊓ (independentRow d B ⊓
    ((Formula.iInf fun i : A => (inRow d B (d i)).not) ⊓
      Formula.iInf fun i : ↥(A ∪ B) => (edge o (d i)).not))

theorem realize_rows :
    letI := model G
    (rows o d A B).Realize w ↔
      Independent G ((w ∘ d) '' A) ∧ Independent G ((w ∘ d) '' B) ∧
      Disjoint ((w ∘ d) '' A) ((w ∘ d) '' B) ∧
      ∀ x ∈ ((w ∘ d) '' A) ∪ ((w ∘ d) '' B), ¬ G.Adj (w o) x := by
  simp only [rows, Formula.realize_inf, realize_independentRow, Formula.realize_iInf,
    Formula.realize_not, realize_inRow, realize_edge, Set.disjoint_left, ← Set.image_union,
    Set.forall_mem_image, Subtype.forall, Function.comp_apply]

theorem rows_qf : (rows o d A B).IsQF := by
  have ind (S : Set (Fin n)) : (independentRow d S).IsQF :=
    all_qf fun _ => all_qf fun _ => (edge_qf ..).not
  exact (ind A).inf ((ind B).inf ((all_qf fun _ => (inRow_qf ..).not).inf
    (all_qf fun _ => (edge_qf ..).not)))

/-- Four witnesses for o and, for each old tip, a center and its four witnesses. -/
abbrev ReadyVars (n : ℕ) := Fin 4 ⊕ (Fin n × Fin 5)

/-- The center and old diagram satisfy the T3 conditions preceding the test check.
Each old partner is chosen by a finite disjunction over the list. -/
noncomputable def ready (o : α) (d : Fin n → α) (A B : Set (Fin n)) : lang.Formula α :=
  let a (j : Fin 4) : α ⊕ ReadyVars n := .inr (.inl j)
  let b (i : Fin n) (j : Fin 5) : α ⊕ ReadyVars n := .inr (.inr (i, j))
  Formula.iExs (ReadyVars n)
    (T1.ownerMatrix (.inl o) (a 0) (a 1) (a 2) (a 3) ⊓
      ((Formula.iInf fun i => T1.ownerMatrix (b i 0) (b i 1) (b i 2) (b i 3) (b i 4) ⊓
        Formula.iSup fun j => triangle (b i 0) (.inl (d i)) (.inl (d j))) ⊓
      rows (.inl o) (Sum.inl ∘ d) A B))

theorem ready_existential : (ready o d A B).IsExistential := by
  unfold ready
  apply close
  exact (T1.ownerMatrix_qf ..).inf ((all_qf fun _ =>
    (T1.ownerMatrix_qf ..).inf (any_qf fun _ => T1.tri_qf ..)).inf (rows_qf ..))

theorem realize_ready :
    letI := model G
    (ready o d A B).Realize w ↔
      Owner G (w o) ∧ ClosedTips G (Set.range (w ∘ d)) ∧
      Independent G ((w ∘ d) '' A) ∧ Independent G ((w ∘ d) '' B) ∧
      Disjoint ((w ∘ d) '' A) ((w ∘ d) '' B) ∧
      ∀ x ∈ ((w ∘ d) '' A) ∪ ((w ∘ d) '' B), ¬ G.Adj (w o) x := by
  let := model G
  rw [← T2.realize_center G w o]
  simp only [ready, T2.center, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iSup, T1.realize_ownerMatrix, T1.realize_tri, realize_rows,
    Sum.elim_inl, Sum.elim_inr, ← Function.comp_assoc, Sum.elim_comp_inl]
  constructor
  · rintro ⟨s, ho, hp, hr⟩
    refine ⟨⟨s ∘ Sum.inl, ho⟩, ?_, hr⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨cert, j, t⟩ := hp i
    exact ⟨_, _, ⟨_, _, _, _, cert⟩, t, j, rfl⟩
  · rintro ⟨⟨u, ho⟩, hp, hr⟩
    choose c y h using fun i : Fin n => hp (w (d i)) ⟨i, rfl⟩
    choose a b p q cert using fun i => (h i).1
    refine ⟨Sum.elim u (Function.uncurry fun i => ![c i, a i, b i, p i, q i]), ho, ?_, hr⟩
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    refine ⟨cert i, j, ?_⟩
    change Tri G (c i) (w (d i)) ((w ∘ d) j)
    rw [hj]
    exact (h i).2.1

/-- Specify the entire adjacency pattern on the old tips for two fresh vertices. -/
noncomputable def answerMatrix (o x y : α) (d : Fin n → α) (A B : Set (Fin n)) :
    lang.Formula α :=
  triangle o x y ⊓ ((Formula.iInf fun i => (eq (d i) x).not) ⊓
    ((Formula.iInf fun i => (eq (d i) y).not) ⊓
      Formula.iInf fun i =>
        (edge x (d i)).iff (inRow d A (d i)) ⊓ (edge y (d i)).iff (inRow d B (d i))))

theorem realize_answerMatrix (x y : α) (d : Fin n → α) (A B : Set (Fin n)) :
    letI := model G
    (answerMatrix o x y d A B).Realize w ↔
      Tri G (w o) (w x) (w y) ∧ w x ∉ Set.range (w ∘ d) ∧ w y ∉ Set.range (w ∘ d) ∧
      ∀ z ∈ Set.range (w ∘ d), (G.Adj (w x) z ↔ z ∈ (w ∘ d) '' A) ∧
        (G.Adj (w y) z ↔ z ∈ (w ∘ d) '' B) := by
  simp only [answerMatrix, Formula.realize_inf, T1.realize_tri, Formula.realize_iInf,
    Formula.realize_not, realize_eq, Formula.realize_iff, realize_edge, realize_inRow]
  rw [Set.forall_mem_range]
  simp only [Set.mem_range, not_exists, Function.comp_apply]

/-- The conclusion of T3 quantifies just the two new tips. -/
noncomputable def answer (o : α) (d : Fin n → α) (A B : Set (Fin n)) : lang.Formula α :=
  Formula.iExs (Fin 2) (answerMatrix (.inl o) (.inr 0) (.inr 1) (Sum.inl ∘ d) A B)

theorem realize_answer :
    letI := model G
    (answer o d A B).Realize w ↔
      ∃ x y, Tri G (w o) x y ∧ x ∉ Set.range (w ∘ d) ∧ y ∉ Set.range (w ∘ d) ∧
        ∀ z ∈ Set.range (w ∘ d), (G.Adj x z ↔ z ∈ (w ∘ d) '' A) ∧
          (G.Adj y z ↔ z ∈ (w ∘ d) '' B) := by
  simp only [answer, Formula.realize_iExs, realize_answerMatrix, Sum.elim_inl, Sum.elim_inr,
    ← Function.comp_assoc, Sum.elim_comp_inl]
  exact ⟨fun ⟨p, h⟩ => ⟨p 0, p 1, h⟩, fun ⟨x, y, h⟩ => ⟨![x, y], h⟩⟩

private theorem iff_qf {φ ψ : lang.Formula α} (h : φ.IsQF) (k : ψ.IsQF) :
    (φ.iff ψ).IsQF :=
  (h.imp k).inf (k.imp h)

theorem answerMatrix_qf (x y : α) (d : Fin n → α) (A B : Set (Fin n)) :
    (answerMatrix o x y d A B).IsQF :=
  (T1.tri_qf ..).inf ((all_qf fun _ => (eq_qf ..).not).inf
    ((all_qf fun _ => (eq_qf ..).not).inf (all_qf fun _ =>
      (iff_qf (edge_qf ..) (inRow_qf ..)).inf (iff_qf (edge_qf ..) (inRow_qf ..)))))

theorem answer_existential : (answer o d A B).IsExistential :=
  close (answerMatrix_qf ..)

end VCSimpler.FO.TriangleGraph.Scheme
