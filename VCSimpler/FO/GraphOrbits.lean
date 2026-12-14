module

public import VCSimpler.FO.GraphAge
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Weak homogeneity from existentially isolated graph types

A tuple needs only the finite induced subgraph containing its existential
witnesses. Conversely a finite extension witnessing weak homogeneity
supplies an existential diagram for the orbit of the original tuple.
-/

@[expose] public section

namespace VCSimpler.FO.GraphAge

open FirstOrder FirstOrder.Language HubFormulas

variable {M N α : Type}

/-- The automorphism agrees on the original finite set. The new vertices
of the larger induced subgraph serve only as witnesses. -/
def WeaklyHomogeneous (G : SimpleGraph M) : Prop :=
  ∀ A : Set M, A.Finite → ∃ B : Set M, B.Finite ∧ ∃ sub : A ⊆ B,
    ∀ f : G.induce B ↪g G, ∃ σ : G ≃g G, ∀ a : A, σ a.val = f ⟨a.val, sub a.property⟩

/-- The roots enumerate distinct vertices of the finite base. -/
def DiagramOrbits (G : SimpleGraph M) : Prop :=
  letI := model G
  ∀ (n : ℕ) (x : Fin n → M), Function.Injective x →
    ∃ d : Diagram (Fin n), d.Occurs x ∧
      ∀ y : Fin n → M, d.Occurs y → ∃ σ : G ≃g G, ∀ i, σ (x i) = y i

/-- Each finite base has an existential formula isolating its orbit in G. -/
def ExistentialOrbits (G : SimpleGraph M) : Prop :=
  letI := model G
  ∀ (n : ℕ) (x : Fin n → M), Function.Injective x →
    ∃ φ : lang.Formula (Fin n), φ.IsExistential ∧ φ.Realize x ∧
      ∀ y : Fin n → M, φ.Realize y → ∃ σ : G ≃g G, ∀ i, σ (x i) = y i

private def asEmbedding {G : SimpleGraph M} {H : SimpleGraph N} (f : G ↪g H) :
    letI := model G
    letI := model H
    M ↪[lang] N := by
  let := model G
  let := model H
  refine { toEmbedding := f.toEmbedding, map_fun' := fun {_} a => (nomatch a), map_rel' := ?_ }
  intro n R x
  cases R
  exact f.map_rel_iff

/-- Realize an existential formula already on a finite induced subgraph,
keeping the values of both the free variables and the bound parameters. -/
private theorem finite_realize (G : SimpleGraph M) [Finite α] {n : ℕ}
    {φ : lang.BoundedFormula α n} (h : φ.IsExistential) :
    letI := model G
    ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs →
      ∃ B : Set M, B.Finite ∧ ∃ (w : α → B) (ys : Fin n → B),
        Subtype.val ∘ w = v ∧ Subtype.val ∘ ys = xs ∧
          letI := model (G.induce B)
          φ.Realize w ys := by
  let := model G
  induction h with
  | of_isQF q =>
    intro v xs hv
    let B := Set.range v ∪ Set.range xs
    let w : α → B := fun i => ⟨v i, .inl (Set.mem_range_self i)⟩
    let ys : _ → B := fun i => ⟨xs i, .inr (Set.mem_range_self i)⟩
    refine ⟨B, (Set.finite_range v).union (Set.finite_range xs), w, ys, rfl, rfl, ?_⟩
    let := model (G.induce B)
    exact (q.realize_embedding (asEmbedding (SimpleGraph.Embedding.induce (G := G) B))
      (v := w) (xs := ys)).mp hv
  | @ex n ψ _ ih =>
    intro v xs hv
    obtain ⟨a, ha⟩ := BoundedFormula.realize_ex.mp hv
    obtain ⟨B, fin, w, ys, hw, hy, ok⟩ := ih v (Fin.snoc xs a) ha
    refine ⟨B, fin, w, Fin.init ys, hw, ?_, ?_⟩
    · rw [Fin.comp_init, hy, Fin.init_snoc]
    · let := model (G.induce B)
      exact BoundedFormula.realize_ex.mpr ⟨ys (Fin.last n), by rwa [Fin.snoc_init_self]⟩

variable {G : SimpleGraph M}

/-- The finite witness works for every induced embedding into G at once. -/
theorem ExistentialOrbits.weaklyHomogeneous (h : ExistentialOrbits G) : WeaklyHomogeneous G := by
  let := model G
  intro A fin
  let _ := fin.fintype
  let t := (Fintype.equivFin A).symm
  let x := Subtype.val ∘ t
  obtain ⟨φ, ex, hx, orbit⟩ := h _ x (Subtype.val_injective.comp t.injective)
  obtain ⟨B, fb, w, ys, hw, _, ok⟩ := finite_realize G ex x default hx
  have sub : A ⊆ B := by
    intro a ha
    obtain ⟨i, hi⟩ := t.surjective ⟨a, ha⟩
    have eq : (w i).val = a := (congrFun hw i).trans (congrArg Subtype.val hi)
    exact eq ▸ (w i).property
  refine ⟨B, fb, sub, fun f => ?_⟩
  let := model (G.induce B)
  have mapped := ex.realize_embedding (asEmbedding f) (v := w) (xs := ys) ok
  rw [Subsingleton.elim (asEmbedding f ∘ ys) (default : Fin 0 → M)] at mapped
  obtain ⟨σ, agree⟩ := orbit (f ∘ w) mapped
  refine ⟨σ, fun a => ?_⟩
  obtain ⟨i, rfl⟩ := t.surjective a
  exact (agree i).trans (congrArg f (Subtype.ext (congrFun hw i)))

/-- Label a finite extension by an initial segment of the natural numbers.
Every occurrence of its diagram is an induced embedding of that extension. -/
theorem WeaklyHomogeneous.diagramOrbits (h : WeaklyHomogeneous G) : DiagramOrbits G := by
  let := model G
  intro n x inj
  obtain ⟨B, fin, sub, extend⟩ := h (Set.range x) (Set.finite_range x)
  let _ := fin.fintype
  let t := Fintype.equivFin B
  let root : Fin n ↪ B := ⟨fun i => ⟨x i, sub (Set.mem_range_self i)⟩,
    fun _ _ eq => inj (congrArg Subtype.val eq)⟩
  let d : Diagram (Fin n) :=
    ⟨_, (G.induce B).comap t.symm, root.trans t.toEmbedding⟩
  refine ⟨d, ⟨t.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_,
    fun _ _ => Iff.rfl⟩, ?_⟩
  · exact fun i => congrArg Subtype.val (t.symm_apply_apply (root i))
  rintro y ⟨f, hf, edges⟩
  have adj (a b : B) : G.Adj (f (t a)) (f (t b)) ↔ (G.induce B).Adj a b := by
    have e := edges (t a) (t b)
    change G.Adj (f (t a)) (f (t b)) ↔ (G.induce B).Adj (t.symm (t a)) (t.symm (t b)) at e
    rwa [t.symm_apply_apply, t.symm_apply_apply] at e
  let F : G.induce B ↪g G := ⟨t.toEmbedding.trans f, fun {a b} => adj a b⟩
  obtain ⟨σ, agree⟩ := extend F
  exact ⟨σ, fun i => (agree ⟨x i, Set.mem_range_self i⟩).trans (hf i)⟩

private theorem sign_qf (p : Prop) {φ : lang.Formula α} (h : φ.IsQF) :
    (Diagram.sign p φ).IsQF := by
  unfold Diagram.sign
  split
  · exact h
  · exact h.not

theorem Diagram.formula_existential [Finite α] (d : Diagram α) : d.formula.IsExistential := by
  unfold Diagram.formula
  apply close
  exact (all_qf fun _ => eq_qf ..).inf (all_qf fun _ => all_qf fun _ =>
    (sign_qf _ (eq_qf ..)).inf (sign_qf _ (edge_qf ..)))

theorem DiagramOrbits.existentialOrbits (h : DiagramOrbits G) : ExistentialOrbits G := by
  let := model G
  intro n x inj
  obtain ⟨d, hx, orbit⟩ := h n x inj
  exact ⟨d.formula, d.formula_existential, (d.realize_formula x).mpr hx,
    fun y hy => orbit y ((d.realize_formula y).mp hy)⟩

theorem weaklyHomogeneous_iff_diagramOrbits :
    WeaklyHomogeneous G ↔ DiagramOrbits G :=
  ⟨WeaklyHomogeneous.diagramOrbits, fun h => h.existentialOrbits.weaklyHomogeneous⟩

theorem weaklyHomogeneous_iff_existentialOrbits :
    WeaklyHomogeneous G ↔ ExistentialOrbits G :=
  ⟨fun h => h.diagramOrbits.existentialOrbits, ExistentialOrbits.weaklyHomogeneous⟩

private theorem type_of_automorphism [Nonempty M] (T : lang.Theory) (σ : G ≃g G) :
    letI := model G
    ∀ [M ⊨ T] (x : α → M), T.typeOf x = T.typeOf (σ ∘ x) := by
  let := model G
  intro hT x
  let f : M ≃[lang] M := {
    toEquiv := σ.toEquiv
    map_fun' := fun {_} a => nomatch a
    map_rel' := (asEmbedding σ.toEmbedding).map_rel' }
  apply SetLike.ext
  intro ψ
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact (StrongHomClass.realize_formula f (Formula.equivSentence.symm ψ) (v := x)).symm

/-- For a tuple of distinct vertices, one finite diagram picks out exactly
its realized complete type, and this type is exactly one orbit. -/
theorem weaklyHomogeneous_iff_type_diagrams [Nonempty M] (G : SimpleGraph M) (T : lang.Theory) :
    letI := model G
    ∀ [M ⊨ T], WeaklyHomogeneous G ↔
      ∀ (n : ℕ) (x : Fin n → M), Function.Injective x →
        ∃ d : Diagram (Fin n), ∀ y : Fin n → M,
          (d.Occurs y ↔ T.typeOf x = T.typeOf y) ∧
          (T.typeOf x = T.typeOf y ↔ ∃ σ : G ≃g G, ∀ i, σ (x i) = y i) := by
  let := model G
  intro hT
  rw [weaklyHomogeneous_iff_diagramOrbits]
  constructor
  · intro h n x inj
    obtain ⟨d, hx, orbit⟩ := h n x inj
    refine ⟨d, fun y => ?_⟩
    have same (eq : T.typeOf x = T.typeOf y) : d.Occurs y := by
      rwa [← Diagram.mem_types T d y, ← eq, Diagram.mem_types]
    have back : (∃ σ : G ≃g G, ∀ i, σ (x i) = y i) → T.typeOf x = T.typeOf y := by
      rintro ⟨σ, hs⟩
      rw [← show σ ∘ x = y from funext hs]
      exact type_of_automorphism T σ x
    exact ⟨⟨fun hy => back (orbit y hy), same⟩, ⟨fun eq => orbit y (same eq), back⟩⟩
  · intro h n x inj
    obtain ⟨d, hd⟩ := h n x inj
    exact ⟨d, (hd x).1.mpr rfl, fun y hy => (hd y).2.mp ((hd y).1.mp hy)⟩

/-- Only isolation among tuples realized in this graph is required. -/
theorem weaklyHomogeneous_of_types [Nonempty M] (G : SimpleGraph M) (T : lang.Theory) :
    letI := model G
    ∀ [M ⊨ T],
    (∀ (n : ℕ) (x y : Fin n → M), T.typeOf x = T.typeOf y →
      ∃ σ : G ≃g G, ∀ i, σ (x i) = y i) →
    (∀ (n : ℕ) (x : Fin n → M), ∃ φ : lang.Formula (Fin n), φ.IsExistential ∧ φ.Realize x ∧
      ∀ y : Fin n → M, φ.Realize y → T.typeOf x = T.typeOf y) →
    WeaklyHomogeneous G := by
  let := model G
  intro hT hom isolate
  apply ExistentialOrbits.weaklyHomogeneous
  intro n x _
  obtain ⟨φ, ex, hx, unique⟩ := isolate n x
  exact ⟨φ, ex, hx, fun y hy => hom n x y (unique y hy)⟩

end VCSimpler.FO.GraphAge
