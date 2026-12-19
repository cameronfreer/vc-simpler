module

public import VCSimpler.FO.TriangleFormulas

/-! # The triangle axioms in the language of a single adjacency relation

Separate existence and uniqueness of the center. In the premises of the
uniqueness and incidence rules, quantify the two-triangle witnesses universally.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

variable {V : Type*} {α : Type}

namespace T1

variable {n m : ℕ}

/-- Close the two lists of variables in their given order. -/
def allEx (φ : lang.Formula (Fin n ⊕ Fin m)) : lang.Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)
    (BoundedFormula.relabel (id : Fin n ⊕ Fin m → Fin n ⊕ Fin m) φ).exs).alls

private theorem existential_relabel {k : ℕ} {φ : lang.BoundedFormula α k}
    (h : φ.IsExistential) (f : α → Empty ⊕ Fin n) :
    (φ.relabel f).IsExistential :=
  BoundedFormula.IsExistential.recOn h (fun h => (h.relabel f).isExistential)
    (fun _ ih => by rw [BoundedFormula.relabel_ex]; exact ih.ex)

private theorem existential_exs {φ : lang.BoundedFormula α m} (h : φ.IsExistential) :
    φ.exs.IsExistential := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih h.ex

theorem syntax_allEx {φ : lang.Formula (Fin n ⊕ Fin m)} (h : φ.IsQF) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ allEx φ = ψ.alls :=
  ⟨n, _, existential_relabel (existential_exs (h.relabel
    (id : Fin n ⊕ Fin m → Fin n ⊕ Fin m)).isExistential) Sum.inr, rfl⟩

theorem realize_allEx (G : SimpleGraph V) (φ : lang.Formula (Fin n ⊕ Fin m)) :
    letI := model G
    V ⊨ allEx φ ↔ ∀ u : Fin n → V, ∃ w : Fin m → V, φ.Realize (Sum.elim u w) := by
  let := model G
  rw [allEx, Sentence.Realize, BoundedFormula.realize_alls]
  refine forall_congr' fun u => ?_
  rw [Formula.realize_relabel_sumInr, BoundedFormula.realize_exs]
  refine exists_congr fun w => ?_
  rw [BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize,
    Function.comp_id, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]

/-- Two triangles through x, with c outside the first triangle. -/
def ownerMatrix (x a b c d : α) : lang.Formula α :=
  triangle x a b ⊓ (triangle x c d ⊓ ((eq c a).not ⊓ (eq c b).not))

theorem tri_qf (x y z : α) : (triangle x y z).IsQF :=
  (edge_qf ..).inf ((edge_qf ..).inf (edge_qf ..))

theorem ownerMatrix_qf (x a b c d : α) : (ownerMatrix x a b c d).IsQF :=
  (tri_qf ..).inf ((tri_qf ..).inf ((eq_qf ..).not.inf (eq_qf ..).not))

theorem realize_tri (G : SimpleGraph V) (v : α → V) (x y z : α) :
    letI := model G
    (triangle x y z).Realize v ↔ Tri G (v x) (v y) (v z) := by
  simp only [triangle, Tri, Formula.realize_inf, realize_edge]

theorem realize_ownerMatrix (G : SimpleGraph V) (v : α → V) (x a b c d : α) :
    letI := model G
    (ownerMatrix x a b c d).Realize v ↔
      Tri G (v x) (v a) (v b) ∧ Tri G (v x) (v c) (v d) ∧ v c ≠ v a ∧ v c ≠ v b := by
  simp only [ownerMatrix, Formula.realize_inf, realize_tri, Formula.realize_not, realize_eq, ne_eq]

/-- Every vertex lies in a triangle. -/
def cover : lang.Sentence :=
  allEx (n := 1) (m := 2) (triangle (.inl 0) (.inr 0) (.inr 1))

/-- In each triangle at least one vertex has two distinct triangles. -/
def hasOwner : lang.Sentence :=
  allEx (n := 3) (m := 4) (triangle (.inl 0) (.inl 1) (.inl 2) ⟹
    (ownerMatrix (.inl 0) (.inr 0) (.inr 1) (.inr 2) (.inr 3) ⊔
    (ownerMatrix (.inl 1) (.inr 0) (.inr 1) (.inr 2) (.inr 3) ⊔
     ownerMatrix (.inl 2) (.inr 0) (.inr 1) (.inr 2) (.inr 3))))

/-- No ordering of a triangle has two centers in the first two positions. -/
def uniqueOwner : lang.Sentence :=
  allEx (n := 11) (m := 0) (triangle (.inl 0) (.inl 1) (.inl 2) ⟹
    ownerMatrix (.inl 0) (.inl 3) (.inl 4) (.inl 5) (.inl 6) ⟹
    (ownerMatrix (.inl 1) (.inl 7) (.inl 8) (.inl 9) (.inl 10)).not)

/-- Every edge at a center extends to a triangle. -/
def incident : lang.Sentence :=
  allEx (n := 6) (m := 1) (ownerMatrix (.inl 0) (.inl 2) (.inl 3) (.inl 4) (.inl 5) ⟹
    edge (.inl 0) (.inl 1) ⟹ triangle (.inl 0) (.inl 1) (.inr 0))

end T1

/-- The three triangle rules, with separate sentences for existence and uniqueness of a center. -/
def T1 : lang.Theory := {T1.cover, T1.hasOwner, T1.uniqueOwner, T1.incident}

theorem T1_finite : T1.Finite := by
  unfold T1
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- Each T1 sentence is literally a universal closure of an existential formula. -/
theorem T1_forall_exists {σ : lang.Sentence} (h : σ ∈ T1) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls := by
  simp only [T1, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact T1.syntax_allEx (T1.tri_qf ..)
  · exact T1.syntax_allEx ((T1.tri_qf ..).imp
      ((T1.ownerMatrix_qf ..).sup ((T1.ownerMatrix_qf ..).sup (T1.ownerMatrix_qf ..))))
  · exact T1.syntax_allEx ((T1.tri_qf ..).imp
      ((T1.ownerMatrix_qf ..).imp (T1.ownerMatrix_qf ..).not))
  · exact T1.syntax_allEx ((T1.ownerMatrix_qf ..).imp ((edge_qf ..).imp (T1.tri_qf ..)))

namespace T1

variable (G : SimpleGraph V)

theorem realize_cover :
    letI := model G
    V ⊨ cover ↔ ∀ x, ∃ y z, Tri G x y z := by
  simp only [cover, realize_allEx, realize_tri, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h x
    obtain ⟨w, t⟩ := h ![x]
    exact ⟨w 0, w 1, t⟩
  · intro h u
    obtain ⟨y, z, t⟩ := h (u 0)
    exact ⟨![y, z], t⟩

theorem realize_hasOwner :
    letI := model G
    V ⊨ hasOwner ↔
      ∀ x y z, Tri G x y z → Owner G x ∨ Owner G y ∨ Owner G z := by
  simp only [hasOwner, realize_allEx, Formula.realize_imp, Formula.realize_sup,
    realize_tri, realize_ownerMatrix, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h x y z t
    obtain ⟨w, hw⟩ := h ![x, y, z]
    rcases hw t with p | p | p
    · exact .inl ⟨_, _, _, _, p⟩
    · exact .inr (.inl ⟨_, _, _, _, p⟩)
    · exact .inr (.inr ⟨_, _, _, _, p⟩)
  · intro h u
    by_cases t : Tri G (u 0) (u 1) (u 2)
    · rcases h _ _ _ t with ⟨a, b, c, d, p⟩ | ⟨a, b, c, d, p⟩ | ⟨a, b, c, d, p⟩
      · exact ⟨![a, b, c, d], fun _ => .inl p⟩
      · exact ⟨![a, b, c, d], fun _ => .inr (.inl p)⟩
      · exact ⟨![a, b, c, d], fun _ => .inr (.inr p)⟩
    · exact ⟨fun _ => u 0, fun e => (t e).elim⟩

theorem realize_uniqueOwner :
    letI := model G
    V ⊨ uniqueOwner ↔ ∀ x y z, Tri G x y z → Owner G x → ¬ Owner G y := by
  simp only [uniqueOwner, realize_allEx, Formula.realize_imp, Formula.realize_not,
    realize_tri, realize_ownerMatrix, Sum.elim_inl]
  constructor
  · rintro h x y z t ⟨a, b, c, d, p⟩ ⟨e, f, g, i, q⟩
    obtain ⟨_, deny⟩ := h ![x, y, z, a, b, c, d, e, f, g, i]
    exact deny t p q
  · intro h u
    exact ⟨Fin.elim0, fun t p q => h _ _ _ t ⟨_, _, _, _, p⟩ ⟨_, _, _, _, q⟩⟩

theorem realize_incident :
    letI := model G
    V ⊨ incident ↔ ∀ o x, Owner G o → G.Adj o x → ∃ y, Tri G o x y := by
  simp only [incident, realize_allEx, Formula.realize_imp, realize_ownerMatrix,
    realize_tri, realize_edge, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro h o x ⟨a, b, c, d, p⟩ e
    obtain ⟨w, hw⟩ := h ![o, x, a, b, c, d]
    exact ⟨w 0, hw p e⟩
  · intro h u
    by_cases ok : Owner G (u 0) ∧ G.Adj (u 0) (u 1)
    · obtain ⟨y, t⟩ := h _ _ ok.1 ok.2
      exact ⟨![y], fun _ _ => t⟩
    · exact ⟨fun _ => u 0, fun p e => (ok ⟨⟨_, _, _, _, p⟩, e⟩).elim⟩

end T1

/-- On a simple graph the adjacency sentences express exactly the three triangle rules. -/
theorem model_T1_iff (G : SimpleGraph V) :
    letI := model G
    V ⊨ T1 ↔ Laws G := by
  simp only [Theory.model_iff, T1, Set.forall_mem_insert, Set.forall_mem_singleton,
    T1.realize_cover, T1.realize_hasOwner, T1.realize_uniqueOwner, T1.realize_incident]
  constructor
  · rintro ⟨cover, existsOwner, unique, incident⟩
    exact ⟨cover, fun t => ⟨existsOwner _ _ _ t, unique _ _ _ t⟩, fun h => incident _ _ h⟩
  · intro h
    exact ⟨h.cover, fun _ _ _ t => (h.unique t).1, fun _ _ _ t => (h.unique t).2,
      fun _ _ => h.incident⟩

end VCSimpler.FO.TriangleGraph
