module

public import VCSimpler.FO.TriangleFiniteLevels
public import VCSimpler.FO.TriangleTheory
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem

/-! # Completeness and model completeness from finite levels

For a formula with parameters, take a countable elementary submodel containing
the tuple and then one containing the image of the entire first submodel.
This reduces the embedding problem to the finite levels of countable models.

The auxiliary theory uses the symbols occurring in the formula. For the
graph theory, `TriangleFiniteLevels` supplies the symbols tested by the
bounded number of triangles needed for the formula.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

section Countable

variable {D : Language.{0,0}} [Countable D.Symbols] (T : D.Theory)

/-- Take the Skolem closure of a countable tuple and move it to universe zero. -/
private theorem countableFactor {M : Type*} [D.Structure M] [Nonempty M] [h : M ⊨ T]
    {α : Type} [Countable α] (v : α → M) :
    ∃ A : Theory.ModelType.{0,0,0} T, Countable A ∧
      ∃ (i : A ↪ₑ[D] M) (x : α → A), i ∘ x = v := by
  have : Countable (Σ n, (D.sum D.skolem₁).Functions n) :=
    Cardinal.mk_le_aleph0_iff.mp (card_functions_sum_skolem₁_le.trans
      (max_le le_rfl (show D.card ≤ _ from Cardinal.mk_le_aleph0)))
  let U := (Substructure.closure (D.sum D.skolem₁) (Set.range v)).elementarySkolem₁Reduct
  have : Countable U := (Set.countable_range v).substructure_closure (D.sum D.skolem₁)
  let e := equivShrink.{0} U
  let : D.Structure (Shrink.{0} U) := e.inducedStructure
  let i : Shrink.{0} U ↪ₑ[D] M := U.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding
  have : Shrink.{0} U ⊨ T := (i.theory_model_iff T).mpr h
  have : Nonempty (Shrink.{0} U) := e.symm.nonempty
  let u : α → U := fun a => ⟨v a, Substructure.subset_closure (Set.mem_range_self a)⟩
  refine ⟨Theory.ModelType.of T (Shrink.{0} U), e.symm.injective.countable, i, e ∘ u, ?_⟩
  funext a
  exact congrArg U.subtype (e.symm_apply_apply (u a))

/-- Restrict an embedding to a commuting square on two countable models,
keeping any specified tuple on the source side. -/
private theorem countableSquare {M N : Type*} [D.Structure M] [D.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[D] N) {n : ℕ} (v : Fin n → M) :
    ∃ A B : Theory.ModelType.{0,0,0} T, Countable A ∧ Countable B ∧
      ∃ (i : A ↪ₑ[D] M) (j : B ↪ₑ[D] N) (g : A ↪[D] B) (x : Fin n → A),
        i ∘ x = v ∧ j ∘ g = f ∘ i := by
  obtain ⟨A, ca, i, x, hx⟩ := countableFactor T v
  obtain ⟨B, cb, j, y, hy⟩ := countableFactor T (f ∘ i)
  have inj : Function.Injective y := by
    intro a b hab
    apply i.injective
    apply f.injective
    exact (congrFun hy a).symm.trans ((congrArg j hab).trans (congrFun hy b))
  refine ⟨A, B, ca, cb, i, j, { toFun := y, inj' := inj, map_fun' := ?_, map_rel' := ?_ },
    x, hx, hy⟩
  · intro k F z
    apply j.injective
    change (j ∘ y) _ = _
    rw [hy, Function.comp_apply, i.map_fun, f.map_fun, j.map_fun,
      ← Function.comp_assoc j y, hy, Function.comp_assoc]
  · intro k R z
    rw [← j.map_rel R (y ∘ z), ← Function.comp_assoc, hy, Function.comp_assoc,
      f.map_rel, i.map_rel]

private theorem complete_of_countable (sat : T.IsSatisfiable)
    (h : ∀ (A B : Theory.ModelType.{0,0,0} T) [Countable A] [Countable B], A ≅[D] B) :
    T.IsComplete := by
  refine Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr ⟨sat, ?_⟩
  intro M N
  obtain ⟨A, ca, i, _⟩ := countableFactor T (Empty.elim : Empty → M)
  obtain ⟨B, cb, j, _⟩ := countableFactor T (Empty.elim : Empty → N)
  exact i.elementarilyEquivalent.symm.trans ((h A B).trans j.elementarilyEquivalent)

private theorem elementary_of_countable
    (h : ∀ (A B : Theory.ModelType.{0,0,0} T) [Countable A] [Countable B] (g : A ↪[D] B),
      ∃ e : A ↪ₑ[D] B, ∀ a, e a = g a)
    {M N : Type*} [D.Structure M] [D.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ T] [N ⊨ T] (f : M ↪[D] N) :
    ∃ e : M ↪ₑ[D] N, e.toEmbedding = f := by
  refine ⟨⟨f, ?_⟩, rfl⟩
  intro n φ v
  obtain ⟨A, B, ca, cb, i, j, g, x, rfl, square⟩ := countableSquare T f v
  obtain ⟨e, he⟩ := h A B g
  have eq : f ∘ (i ∘ x) = j ∘ (e ∘ x) := by
    rw [← Function.comp_assoc, ← square, Function.comp_assoc, funext he]
  rw [eq, j.map_formula, e.map_formula, i.map_formula]

end Countable

variable {L : Language.{0,0}}

/-- At every finite set of symbols the countable models have isomorphic reducts. -/
def FiniteRelationIsomorphisms (S : L.Theory) : Prop :=
  ∀ (X Y : Theory.ModelType.{0,0,0} S) [Countable X] [Countable Y]
    (s : Finset (Σ n, L.Relations n)), ∃ e : X ≃ Y, PreservesRelations s e

/-- At a finite set of symbols one can prescribe the restriction of a given
embedding to a finite tuple in the source model. -/
def FiniteRelationExtensions (S : L.Theory) : Prop :=
  ∀ (X Y : Theory.ModelType.{0,0,0} S) [Countable X] [Countable Y]
    (f : X ↪[L] Y) (s : Finset (Σ n, L.Relations n)) (n : ℕ) (x : Fin n → X),
    ∃ e : X ≃ Y, PreservesRelations s e ∧ ∀ i, e (x i) = f (x i)

section Auxiliary

variable [L.IsRelational] {α X Y : Type} [L.Structure X] [L.Structure Y] {n : ℕ}

private theorem transport_term (e : X ≃ Y) (v : α → X) (x : Fin n → X)
    (t : L.Term (α ⊕ Fin n)) :
    t.realize (Sum.elim (e ∘ v) (e ∘ x)) = e (t.realize (Sum.elim v x)) := by
  cases t with
  | var a => cases a <;> rfl
  | func f _ => exact isEmptyElim f

/-- A relational formula only tests a finite set of symbols. In the
quantifier case the same equivalence supplies all choices of the new variable. -/
private theorem finite_support (X Y : Type) [L.Structure X] [L.Structure Y]
    (φ : L.BoundedFormula α n) :
    ∃ s : Finset (Σ n, L.Relations n), ∀ e : X ≃ Y, PreservesRelations s e →
      ∀ v x, φ.Realize (e ∘ v) (e ∘ x) ↔ φ.Realize v x := by
  classical
  induction φ with
  | falsum => exact ⟨∅, fun _ _ _ _ => Iff.rfl⟩
  | equal t u =>
    refine ⟨∅, fun e _ v x => ?_⟩
    simp only [BoundedFormula.Realize, transport_term, e.injective.eq_iff]
  | rel R ts =>
    refine ⟨{⟨_, R⟩}, fun e h v x => ?_⟩
    simp only [BoundedFormula.Realize, transport_term]
    exact h R (Finset.mem_singleton_self _) (fun i => (ts i).realize (Sum.elim v x))
  | imp _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun e h v x => ?_⟩
    exact imp_congr (hs e (fun R m => h R (Finset.mem_union_left t m)) v x)
      (ht e (fun R m => h R (Finset.mem_union_right s m)) v x)
  | all _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun e h v x => ?_⟩
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all, e.surjective.forall]
    exact forall_congr' fun a => by rw [← Fin.comp_snoc, hs e h]

variable [∀ n, Encodable (L.Relations n)] {S : L.Theory}

/-- The same finite reducts give completeness of the auxiliary theory. -/
theorem FiniteRelationIsomorphisms.isComplete
    (levels : FiniteRelationIsomorphisms S) (sat : S.IsSatisfiable) : S.IsComplete := by
  apply complete_of_countable S sat
  intro A B ca cb
  apply elementarilyEquivalent_iff.mpr
  intro φ
  obtain ⟨s, hs⟩ := finite_support A B φ
  obtain ⟨e, he⟩ := levels A B s
  have h := hs e he default default
  rw [Unique.eq_default (e ∘ (default : Empty → A)),
    Unique.eq_default (e ∘ (default : Fin 0 → A))] at h
  exact h.symm

/-- Every embedding of auxiliary models is elementary when its finite
restrictions extend at each finite level of countable models. -/
theorem FiniteRelationExtensions.modelComplete (levels : FiniteRelationExtensions S)
    {M N : Type*} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ S] [N ⊨ S] (f : M ↪[L] N) :
    ∃ e : M ↪ₑ[L] N, e.toEmbedding = f := by
  apply elementary_of_countable S _ f
  intro A B ca cb g
  refine ⟨⟨g, ?_⟩, fun _ => rfl⟩
  intro k φ v
  obtain ⟨s, hs⟩ := finite_support A B φ
  obtain ⟨e, he, agree⟩ := levels A B g s k v
  have h := hs e he v default
  rw [show e ∘ v = g ∘ v from funext agree, Unique.eq_default (e ∘ (default : Fin 0 → A))] at h
  exact h

end Auxiliary

private theorem graphSymbols_countable : Countable lang.Symbols := by
  have one : ∀ r : (Σ n, Rel n), r = ⟨2, .adj⟩ := by
    rintro ⟨_, r⟩
    cases r
    rfl
  have : Subsingleton (Σ n, Rel n) := ⟨fun a b => (one a).trans (one b).symm⟩
  change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n, Rel n))
  infer_instance

attribute [local instance] graphSymbols_countable

variable [∀ n, Encodable (L.Relations n)] [L.IsRelational] (S : L.Theory)

/-- Every nonempty countable graph model has a nonempty countable center model. -/
private theorem countablePresentation (V : Type) [M : lang.Structure V]
    [Nonempty V] [Countable V] (h : V ⊨ theory S) :
    ∃ G : SimpleGraph V, model G = M ∧
      ∃ X : Theory.ModelType.{0,0,0} S, Countable X ∧ ∃ u : X → V, Presents G u (reports L X) := by
  obtain ⟨G, eq, hX, p⟩ := models_are_graphs S V h
  let := T2.decode L G
  have : Nonempty {x // Owner G x} := by
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨y, z, t⟩ := p.laws.cover x
    rcases (p.laws.unique t).1 with hx | hy | hz
    · exact ⟨⟨x, hx⟩⟩
    · exact ⟨⟨y, hy⟩⟩
    · exact ⟨⟨z, hz⟩⟩
  refine ⟨G, eq, Theory.ModelType.of S {x // Owner G x}, ?_, Subtype.val, p⟩
  change Countable {x // Owner G x}
  infer_instance

/-- Presentation and decoding preserve satisfiability. Only countable
nonempty auxiliary models need to be infinite. -/
theorem theory_isSatisfiable_iff
    (large : ∀ (X : Theory.ModelType.{0,0,0} S) [Countable X], Infinite X) :
    (theory S).IsSatisfiable ↔ S.IsSatisfiable := by
  constructor
  · rintro ⟨V⟩
    obtain ⟨A, ca, _⟩ := countableFactor (theory S) (Empty.elim : Empty → V)
    obtain ⟨_, _, X, _⟩ := countablePresentation S A A.is_model
    exact ⟨X⟩
  · rintro ⟨M⟩
    obtain ⟨X, cx, _⟩ := countableFactor S (Empty.elim : Empty → M)
    have := large X
    obtain ⟨G, _, hG⟩ := present_model S X X.is_model
    let := model G
    exact ⟨Theory.ModelType.of (theory S) (Frame.Vertex X)⟩

private theorem countable_agreement (levels : FiniteRelationIsomorphisms S)
    (V W : Type) [M : lang.Structure V] [N : lang.Structure W]
    [Nonempty V] [Nonempty W] [Countable V] [Countable W]
    (h : V ⊨ theory S) (k : W ⊨ theory S) : V ≅[lang] W := by
  obtain ⟨G, e, X, cx, u, p⟩ := countablePresentation S V h
  obtain ⟨H, d, Y, cy, v, q⟩ := countablePresentation S W k
  subst M N
  exact p.elementarilyEquivalent_of_finite_relations q (levels X Y)

/-- Completeness of the graph theory from finite reducts of auxiliary models. -/
theorem theory_isComplete (sat : S.IsSatisfiable)
    (large : ∀ (X : Theory.ModelType.{0,0,0} S) [Countable X], Infinite X)
    (levels : FiniteRelationIsomorphisms S) : (theory S).IsComplete := by
  apply complete_of_countable (theory S) ((theory_isSatisfiable_iff S large).mpr sat)
  intro A B ca cb
  exact countable_agreement S levels A B A.is_model B.is_model

private theorem countable_elementary
    (large : ∀ (X : Theory.ModelType.{0,0,0} S) [Countable X], Infinite X)
    (levels : FiniteRelationExtensions S)
    (V W : Type) [M : lang.Structure V] [N : lang.Structure W]
    [Nonempty V] [Nonempty W] [Countable V] [Countable W]
    (h : V ⊨ theory S) (k : W ⊨ theory S) (f : V ↪[lang] W) :
    ∃ e : V ↪ₑ[lang] W, ∀ a, e a = f a := by
  obtain ⟨G, e, X, cx, u, p⟩ := countablePresentation S V h
  obtain ⟨H, d, Y, cy, v, q⟩ := countablePresentation S W k
  subst M N
  let := model G
  let := model H
  have := large X
  have := large Y
  let F : G ↪g H := {
    toEmbedding := f.toEmbedding
    map_rel_iff' := fun {a b} => f.map_rel adj ![a, b] }
  exact p.elementaryEmbedding_of_center_extensions q F (levels X Y)

/-- Model completeness for arbitrary universes. Every embedding between
nonempty models of the graph theory underlies an elementary embedding. -/
theorem theory_modelComplete
    (large : ∀ (X : Theory.ModelType.{0,0,0} S) [Countable X], Infinite X)
    (levels : FiniteRelationExtensions S)
    {M N : Type*} [lang.Structure M] [lang.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ theory S] [N ⊨ theory S] (f : M ↪[lang] N) :
    ∃ e : M ↪ₑ[lang] N, e.toEmbedding = f := by
  apply elementary_of_countable (theory S) _ f
  intro A B ca cb
  exact countable_elementary S large levels A B A.is_model B.is_model

end VCSimpler.FO.TriangleGraph
