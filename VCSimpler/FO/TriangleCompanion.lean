module

public import VCSimpler.FO.TriangleElementary
public import VCSimpler.FO.TriangleHenson
public import VCSimpler.FO.TrianglePrenex
public import VCSimpler.FO.TriangleErasure
public import VCSimpler.FO.AuxiliaryAxioms
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # The Henson theory in the language of adjacency

Finite tuple homogeneity makes every embedding of Henson models elementary.
Erasing the matchings preserves the age of the Henson graph, so the erased
theory and the Henson theory have the same universal consequences.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

/-- Each model of T embeds as an induced substructure of a model of U.
We use the same model universe as mathlib's sentence entailment. -/
def EmbedsIn (T U : lang.Theory) : Prop :=
  ∀ M : Theory.ModelType.{0,0,0} T, ∃ N : Theory.ModelType.{0,0,0} U, Nonempty (M ↪[lang] N)

/-- The first theory is model complete and each theory's models embed
into models of the other. Both theories use exactly the adjacency language. -/
structure IsModelCompanion (C T : lang.Theory) : Prop where
  elementary : ∀ (M N : Theory.ModelType.{0,0,0} C) (f : M ↪[lang] N),
    ∃ e : M ↪ₑ[lang] N, e.toEmbedding = f
  intoCompanion : EmbedsIn T C
  intoOriginal : EmbedsIn C T

theorem EmbedsIn.universal {T U : lang.Theory} (h : EmbedsIn T U)
    {σ : lang.Sentence} (u : σ.IsUniversal) (a : U ⊨ᵇ σ) : T ⊨ᵇ σ := by
  apply Theory.models_sentence_iff.mpr
  intro M
  obtain ⟨N, ⟨f⟩⟩ := h M
  apply u.realize_embedding f
  rw [Subsingleton.elim (f ∘ default) default, Subsingleton.elim (f ∘ default) default]
  exact a.realize_sentence N

theorem IsModelCompanion.universal_iff {C T : lang.Theory} (h : IsModelCompanion C T)
    {σ : lang.Sentence} (u : σ.IsUniversal) : C ⊨ᵇ σ ↔ T ⊨ᵇ σ :=
  ⟨h.intoCompanion.universal u, h.intoOriginal.universal u⟩

namespace Henson

variable {V W α : Type} {G : SimpleGraph V} {H : SimpleGraph W} {m n : ℕ}

/-- The two lists name the required neighbors and nonneighbors. Repetitions
within a list do not affect the extension problem. -/
noncomputable def premise (a : Fin m → α) (b : Fin n → α) : lang.Formula α :=
  (Formula.iInf fun i => Formula.iInf fun j => (edge (a i) (a j)).not) ⊓
    (Formula.iInf fun i => Formula.iInf fun j => (eq (a i) (b j)).not)

theorem premise_qf (a : Fin m → α) (b : Fin n → α) : (premise a b).IsQF :=
  (all_qf fun _ => all_qf fun _ => (edge_qf ..).not).inf
    (all_qf fun _ => all_qf fun _ => (eq_qf ..).not)

noncomputable def conclusion (a : Fin m → α) (b : Fin n → α) (x : α) : lang.Formula α :=
  (Formula.iInf fun i => edge x (a i)) ⊓
    (Formula.iInf fun j => (eq x (b j)).not ⊓ (edge x (b j)).not)

theorem conclusion_qf (a : Fin m → α) (b : Fin n → α) (x : α) :
    (conclusion a b x).IsQF :=
  (all_qf fun _ => edge_qf ..).inf (all_qf fun _ => (eq_qf ..).not.inf (edge_qf ..).not)

noncomputable def request (m n : ℕ) : lang.Sentence :=
  let a : Fin m → Fin m ⊕ Fin n := Sum.inl
  let b : Fin n → Fin m ⊕ Fin n := Sum.inr
  let p := T2.Matrix.pure _ (premise_qf a b)
  let q := T2.Matrix.pure _ (conclusion_qf (Sum.inl ∘ a) (Sum.inl ∘ b) (.inr ()))
  p.rule q.bind

def noTriangles : lang.Sentence :=
  T1.allEx (n := 3) (m := 0) (triangle (.inl 0) (.inl 1) (.inl 2)).not

/-- The Henson axioms use just the one binary relation of simple graphs. -/
noncomputable def theory : lang.Theory :=
  simpleAxioms ∪ {noTriangles} ∪ {σ | ∃ m n, σ = request m n}

theorem theory_forall_exists {σ : lang.Sentence} (h : σ ∈ theory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  rcases h with (h | h) | ⟨m, n, rfl⟩
  · exact simpleAxioms_forall_exists h
  · obtain rfl : σ = noTriangles := h
    exact T1.syntax_allEx (T1.tri_qf ..).not
  · exact T2.Matrix.rule_forall_exists _ _

theorem realize_noTriangles (G : SimpleGraph V) :
    letI := model G
    V ⊨ noTriangles ↔ ∀ x y z, ¬ Tri G x y z := by
  let := model G
  simp only [noTriangles, T1.realize_allEx, Formula.realize_not, T1.realize_tri, Sum.elim_inl]
  exact ⟨fun h x y z => (h ![x,y,z]).choose_spec,
    fun h w => ⟨Fin.elim0, h (w 0) (w 1) (w 2)⟩⟩

theorem realize_request (G : SimpleGraph V) (m n : ℕ) :
    letI := model G
    V ⊨ request m n ↔
      ∀ (a : Fin m → V) (b : Fin n → V),
        Independent G (Set.range a) → Disjoint (Set.range a) (Set.range b) →
        ∃ x, x ∉ Set.range a ∪ Set.range b ∧ (∀ i, G.Adj x (a i)) ∧
          ∀ j, ¬ G.Adj x (b j) := by
  let := model G
  rw [request, T2.Matrix.realize_rule_of]
  case fill =>
    intro w hw
    rcases isEmpty_or_nonempty V with h | h
    · exfalso
      refine hw ?_
      change (Fin m ⊕ Fin n) ⊕ Empty → V at w
      change (Formula.relabel (Sum.inl : Fin m ⊕ Fin n → (Fin m ⊕ Fin n) ⊕ Empty)
        (premise Sum.inl Sum.inr)).Realize w
      rw [Formula.realize_relabel]
      simp only [premise, Formula.realize_inf, Formula.realize_iInf]
      exact ⟨fun i => isEmptyElim (w (.inl (.inl i))), fun i => isEmptyElim (w (.inl (.inl i)))⟩
    · exact ⟨fun _ => h.some⟩
  simp only [T2.Matrix.holds_bind, T2.Matrix.holds_pure,
    premise, conclusion, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
    realize_edge, realize_eq, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Set.disjoint_range_iff]
  constructor
  · intro h a b ind dis
    obtain ⟨w, yes, no⟩ := h (Sum.elim a b)
      ⟨fun i j => ind (Set.mem_range_self i) (Set.mem_range_self j), dis⟩
    refine ⟨w (), ?_, yes, fun j => (no j).2⟩
    rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact (yes i).ne hi.symm
    · exact (no j).1 hj.symm
  · rintro h w ⟨ind, dis⟩
    have ha : Independent G (Set.range (w ∘ Sum.inl)) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ind i j
    obtain ⟨x, fresh, yes, no⟩ := h _ (w ∘ Sum.inr) ha dis
    exact ⟨fun _ => x, yes, fun j => ⟨fun e => fresh (.inr ⟨j, e.symm⟩), no j⟩⟩

theorem model_iff (G : SimpleGraph V) :
    letI := model G
    V ⊨ theory ↔ (∀ x y z, ¬ Tri G x y z) ∧ HensonExtension G Set.univ := by
  let := model G
  rw [theory, Theory.model_union_iff, Theory.model_union_iff,
    and_iff_right (model_simpleAxioms G)]
  simp only [Theory.model_iff, Set.mem_singleton_iff, forall_eq, realize_noTriangles,
    Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h A B fa fb _ _ dis ind
    let _ := fa.fintype
    let _ := fb.fintype
    let a := Subtype.val ∘ (Fintype.equivFin A).symm
    let b := Subtype.val ∘ (Fintype.equivFin B).symm
    have ra : Set.range a = A := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => hi ▸ ((Fintype.equivFin A).symm i).property,
        fun hx => ⟨Fintype.equivFin A ⟨x,hx⟩, by simp [a]⟩⟩
    have rb : Set.range b = B := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => hi ▸ ((Fintype.equivFin B).symm i).property,
        fun hx => ⟨Fintype.equivFin B ⟨x,hx⟩, by simp [b]⟩⟩
    have q := (realize_request G _ _).mp (h _ ⟨_, _, rfl⟩) a b
    rw [ra, rb] at q
    obtain ⟨x, fresh, yes, no⟩ := q ind dis
    refine ⟨x, trivial, fresh, ?_, ?_⟩
    · rw [← ra, Set.forall_mem_range]
      exact yes
    · rw [← rb, Set.forall_mem_range]
      exact no
  · rintro ext _ ⟨m, n, rfl⟩
    rw [realize_request]
    intro a b ind dis
    obtain ⟨x, _, fresh, yes, no⟩ := ext _ _ (Set.finite_range a) (Set.finite_range b)
      (Set.subset_univ _) (Set.subset_univ _) dis ind
    exact ⟨x, fresh, fun i => yes _ (Set.mem_range_self i), fun j => no _ (Set.mem_range_self j)⟩

theorem simple_subset : simpleAxioms ⊆ theory := fun _ h => .inl (.inl h)

private theorem tuple_iso (V W : Type) [M : lang.Structure V] [N : lang.Structure W]
    [Nonempty V] [Nonempty W] [Countable V] [Countable W]
    (h : V ⊨ theory) (k : W ⊨ theory) (v : Fin n → V) (w : Fin n → W)
    (agree : ∀ i j, (v i = v j ↔ w i = w j) ∧
      (Structure.RelMap adj ![v i, v j] ↔ Structure.RelMap adj ![w i, w j])) :
    ∃ e : V ≃[lang] W, ∀ i, e (v i) = w i := by
  obtain ⟨G, a⟩ := exists_graph_model V (h.mono simple_subset)
  obtain ⟨H, b⟩ := exists_graph_model W (k.mono simple_subset)
  subst M N
  let := model G
  let := model H
  obtain ⟨freeG, extG⟩ := (model_iff G).mp h
  obtain ⟨freeH, extH⟩ := (model_iff H).mp k
  obtain ⟨e, he⟩ := extG.extend_iso extH freeG freeH v w agree
  refine ⟨{ toEquiv := e.toEquiv, map_fun' := fun {_} f => (nomatch f), map_rel' := ?_ }, he⟩
  intro n R x
  cases R
  exact e.map_rel_iff

private theorem relational : lang.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

private instance graphRelations (n : ℕ) : Encodable (lang.Relations n) where
  encode _ := 0
  decode i := if h : 2 = n then
      if i = 0 then some (h ▸ Rel.adj) else none
    else none
  encodek r := by
    change Rel n at r
    cases r
    rfl

attribute [local instance] relational

/-- A countable Henson model is homogeneous on every finite tuple, even
when we prescribe the target tuple using an embedding into a second model. -/
theorem finite_extensions : FiniteRelationExtensions theory := by
  intro A B ca cb f s n v
  have edge (i j) : Structure.RelMap adj ![v i, v j] ↔
      Structure.RelMap adj ![f (v i), f (v j)] := by
    rw [← f.map_rel adj ![v i, v j] ]
    have eq : f ∘ ![v i, v j] = ![f (v i), f (v j)] := by
      funext l
      fin_cases l <;> rfl
    rw [eq]
  obtain ⟨e, he⟩ := tuple_iso A B A.is_model B.is_model v (f ∘ v) (fun i j =>
    ⟨f.injective.eq_iff.symm, edge i j⟩)
  exact ⟨e.toEquiv, fun R _ x => e.map_rel R x, he⟩

/-- Model completeness in the language consisting only of adjacency.
The two carriers can belong to different universes. -/
theorem modelComplete {M N : Type*} [lang.Structure M] [lang.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ theory] [N ⊨ theory] (f : M ↪[lang] N) :
    ∃ e : M ↪ₑ[lang] N, e.toEmbedding = f :=
  finite_extensions.modelComplete f

/-- Take the tips over infinitely many centers of a graph presentation. -/
theorem isSatisfiable : theory.IsSatisfiable := by
  obtain ⟨G, p⟩ := Presents.exists_graph (X := ℕ) (fun _ _ => True)
  let S := {o | Owner G o}
  have inf : S.Infinite := by
    apply (Set.infinite_range_of_injective p.inj).mono
    rintro _ ⟨x, rfl⟩
    exact p.owns x
  let H := G.induce (Over G S)
  have ext : HensonExtension H Set.univ :=
    (henson_extension p.laws p.ext.sparse inf (fun _ h => h)).induce
  have free : ∀ x y z, ¬ Tri H x y z := fun x y z =>
    show ¬ Tri G x.val y.val z.val from
      over_triangle_free p.laws x.property y.property z.property
  obtain ⟨x, _⟩ := ext ∅ ∅ Set.finite_empty Set.finite_empty (Set.empty_subset _)
    (Set.empty_subset _) (Set.disjoint_empty _) (fun _ h => h.elim)
  have : Nonempty (Over G S) := ⟨x⟩
  let := model H
  have := (model_iff H).mpr ⟨free, ext⟩
  exact ⟨Theory.ModelType.of theory (Over G S)⟩

theorem isComplete : theory.IsComplete := by
  refine FiniteRelationIsomorphisms.isComplete ?_ isSatisfiable
  intro A B ca cb s
  obtain ⟨e, _⟩ := tuple_iso A B A.is_model B.is_model (n := 0) Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i)
  exact ⟨e.toEquiv, fun R _ x => e.map_rel R x⟩

/-- Realize a finite induced subgraph by adjoining one vertex at a time. -/
private theorem copy [Nonempty V] (ext : HensonExtension G Set.univ)
    (free : ∀ x y z, ¬ Tri H x y z) (D : Set W) (fin : D.Finite) :
    ∃ f : W → V, Set.InjOn f D ∧
      ∀ x ∈ D, ∀ y ∈ D, G.Adj (f x) (f y) ↔ H.Adj x y := by
  classical
  induction D, fin using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V, Set.injOn_empty _, by simp⟩
  | @insert x D hx fin ih =>
    obtain ⟨f, inj, edges⟩ := ih
    let A := f '' {y ∈ D | H.Adj x y}
    have sub : A ⊆ f '' D := Set.image_mono (Set.sep_subset _ _)
    have ind : Independent G A := by
      rintro _ ⟨a, ⟨ha, xa⟩, rfl⟩ _ ⟨b, ⟨hb, xb⟩, rfl⟩ ab
      exact free x a b ⟨xa, xb, (edges _ ha _ hb).mp ab⟩
    obtain ⟨u, _, fresh, yes, no⟩ := ext A (f '' D \ A) ((fin.image f).subset sub)
      (fin.image f).sdiff (Set.subset_univ _) (Set.subset_univ _)
      (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha) ind
    have out : u ∉ f '' D := fun h => fresh (or_iff_not_imp_left.mpr fun a => ⟨h, a⟩)
    have cross (y) (hy : y ∈ D) : G.Adj u (f y) ↔ H.Adj x y := by
      refine ⟨fun e => ?_, fun a => yes _ ⟨y, ⟨hy, a⟩, rfl⟩⟩
      have mem : f y ∈ A := by
        by_contra h
        exact no _ ⟨Set.mem_image_of_mem f hy, h⟩ e
      obtain ⟨b, ⟨hb, xb⟩, eq⟩ := mem
      exact inj hb hy eq ▸ xb
    let g := Function.update f x u
    have gx : g x = u := Function.update_self ..
    have gd (y) (hy : y ∈ D) : g y = f y :=
      Function.update_of_ne (fun e : y = x => hx (e ▸ hy)) _ _
    refine ⟨g, ?_, ?_⟩
    · rintro y (rfl | hy) z (rfl | hz) eq
      · rfl
      · rw [gx, gd z hz] at eq
        exact (out ⟨z, hz, eq.symm⟩).elim
      · rw [gx, gd y hy] at eq
        exact (out ⟨y, hy, eq⟩).elim
      · rw [gd y hy, gd z hz] at eq
        exact inj hy hz eq
    · rintro y (rfl | hy) z (rfl | hz)
      · simp
      · rw [gx, gd z hz]
        exact cross z hz
      · rw [gx, gd y hy, G.adj_comm (f y), H.adj_comm y]
        exact cross y hy
      · rw [gd y hy, gd z hz]
        exact edges y hy z hz

theorem age [Nonempty V] (G : SimpleGraph V) [Finite W] (H : SimpleGraph W) :
    letI := model G
    V ⊨ theory → (Nonempty (H ↪g G) ↔ ∀ x y z, ¬ Tri H x y z) := by
  let := model G
  intro h
  obtain ⟨free, ext⟩ := (model_iff G).mp h
  constructor
  · rintro ⟨f⟩ x y z t
    exact free (f x) (f y) (f z)
      ⟨f.map_rel_iff.mpr t.1, f.map_rel_iff.mpr t.2.1, f.map_rel_iff.mpr t.2.2⟩
  · intro hH
    obtain ⟨f, inj, edges⟩ := copy ext hH Set.univ Set.finite_univ
    exact ⟨⟨⟨f, Set.injOn_univ.mp inj⟩, fun {x y} => edges x trivial y trivial⟩⟩

/-- Equality of ages with any of the erased models from the triangle construction. -/
theorem age_iff_erased [Nonempty V] (G : SimpleGraph V) (H : SimpleGraph W)
    (T : lang.Theory) (good : ∀ J : SimpleGraph W, Erasure.Satisfies J T → Erasure.Good J)
    (hH : Erasure.Satisfies H (Erasure.theory T)) {U : Type} [Finite U] (K : SimpleGraph U) :
    letI := model G
    V ⊨ theory → (Nonempty (K ↪g G) ↔ Nonempty (K ↪g H)) :=
  fun hG => (age G K hG).trans (Erasure.age T good hH K).symm

open Filter

/-- Age inclusion gives an embedding into an ultrapower of the target.
A fine ultrafilter on finite vertex sets makes each pair of vertices
belong to the domain of the chosen local embeddings almost everywhere. -/
theorem embeds_of_age [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (included : ∀ {U : Type} [Finite U] (K : SimpleGraph U),
      Nonempty (K ↪g G) → Nonempty (K ↪g H)) (T : lang.Theory) :
    letI := model G
    letI := model H
    W ⊨ T → ∃ N : Theory.ModelType.{0,0,0} T, Nonempty (V ↪[lang] N) := by
  classical
  let := model G
  let := model H
  intro h
  have localMap (s : Finset V) : ∃ f : V → W, ∀ x ∈ s, ∀ y ∈ s,
      (f x = f y ↔ x = y) ∧ (H.Adj (f x) (f y) ↔ G.Adj x y) := by
    obtain ⟨g⟩ := included (G.induce (s : Set V)) ⟨SimpleGraph.Embedding.induce _⟩
    refine ⟨fun x => if hx : x ∈ s then g ⟨x, hx⟩ else Classical.arbitrary W, ?_⟩
    intro x hx y hy
    simp only [hx, hy, dite_true, g.injective.eq_iff, Subtype.mk.injEq, true_and]
    exact g.map_rel_iff
  choose f hf using localMap
  let u := Ultrafilter.of (atTop : Filter (Finset V))
  let P := (u : Filter (Finset V)).Product (fun _ => W)
  have hP : P ⊨ T := by
    refine ⟨fun φ hφ => ?_⟩
    exact (Ultraproduct.sentence_realize (u := u) (M := fun _ => W) φ).mpr
      (Eventually.of_forall fun _ => Theory.realize_sentence_of_mem T hφ)
  let e (x : V) : P := (↑(fun s => f s x) : (u : Filter (Finset V)).Product (fun _ => W))
  have mem (x : V) : ∀ᶠ s in (u : Filter (Finset V)), x ∈ s :=
    (eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)
  have inj : Function.Injective e := by
    intro x y eq
    have he : ∀ᶠ s in (u : Filter (Finset V)), f s x = f s y := Quotient.exact eq
    obtain ⟨s, hs, hx, hy⟩ := (he.and ((mem x).and (mem y))).exists
    exact (hf s x hx y hy).1.mp hs
  have embed : Nonempty (V ↪[lang] P) := by
    refine ⟨{ toFun := e, inj' := inj, map_fun' := fun {_} a => (nomatch a), map_rel' := ?_ }⟩
    intro n R v
    have los := Ultraproduct.realize_formula_cast (u := u) (M := fun _ => W)
      (R.formula Term.var) (fun i s => f s (v i))
    simp only [Formula.realize_rel, Term.realize_var] at los
    refine los.trans ?_
    cases R
    change (∀ᶠ s in (u : Filter (Finset V)), H.Adj (f s (v 0)) (f s (v 1))) ↔ G.Adj (v 0) (v 1)
    constructor
    · intro a
      obtain ⟨s, hs, hx, hy⟩ := (a.and ((mem (v 0)).and (mem (v 1)))).exists
      exact (hf s _ hx _ hy).2.mp hs
    · intro a
      exact ((mem (v 0)).and (mem (v 1))).mono fun s hs => (hf s _ hs.1 _ hs.2).2.mpr a
  exact ⟨Theory.ModelType.of T P, embed⟩

private theorem transfer {T U : lang.Theory}
    (sT : simpleAxioms ⊆ T) (sU : simpleAxioms ⊆ U)
    (M N : Type) [m : lang.Structure M] [n : lang.Structure N] [Nonempty M] [Nonempty N]
    (hM : M ⊨ T) (hN : N ⊨ U)
    (incl : ∀ (G : SimpleGraph M) (H : SimpleGraph N),
      Erasure.Satisfies G T → Erasure.Satisfies H U →
      ∀ {X : Type} [Finite X] (K : SimpleGraph X), Nonempty (K ↪g G) → Nonempty (K ↪g H)) :
    ∃ P : Theory.ModelType.{0,0,0} U, Nonempty (M ↪[lang] P) := by
  obtain ⟨G, a⟩ := exists_graph_model M (hM.mono sT)
  obtain ⟨H, b⟩ := exists_graph_model N (hN.mono sU)
  subst m n
  exact embeds_of_age G H (incl G H hM hN) U hN

/-- Equal ages in all the nonempty graph models suffice for mutual
embeddability into models of the respective theories. -/
theorem modelCompanion_of_age (T : lang.Theory) (simple : simpleAxioms ⊆ T)
    (sat : T.IsSatisfiable)
    (same : ∀ {V W : Type} [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W),
      Erasure.Satisfies G theory → Erasure.Satisfies H T →
      ∀ {X : Type} [Finite X] (K : SimpleGraph X), Nonempty (K ↪g G) ↔ Nonempty (K ↪g H)) :
    IsModelCompanion theory T := by
  obtain ⟨A⟩ := isSatisfiable
  obtain ⟨B⟩ := sat
  refine ⟨fun _ _ f => modelComplete f, ?_, ?_⟩
  · intro M
    apply transfer simple simple_subset M A M.is_model A.is_model
    intro H G hH hG X fin K
    exact (same G H hG hH K).mpr
  · intro M
    apply transfer simple_subset simple M B M.is_model B.is_model
    intro G H hG hH X fin K
    exact (same G H hG hH K).mp

/-- A satisfiable original graph theory provides a model of its erasure. -/
theorem erased_satisfiable (T : lang.Theory) (simple : simpleAxioms ⊆ T)
    (sat : T.IsSatisfiable)
    (good : ∀ {V : Type} (G : SimpleGraph V), Erasure.Satisfies G T → Erasure.Good G) :
    (Erasure.theory T).IsSatisfiable := by
  obtain ⟨M⟩ := sat
  obtain ⟨G, eq⟩ := exists_graph_model M (M.is_model.mono simple)
  have h : Erasure.Satisfies G T := by
    unfold Erasure.Satisfies
    rw [eq]
    exact M.is_model
  have he := (Erasure.erased_model_iff T (good G h)).mpr h
  exact ⟨{ Carrier := M, struc := model (Erasure.erase G), is_model := he }⟩

theorem erasure_modelCompanion (T : lang.Theory) (simple : simpleAxioms ⊆ T)
    (sat : T.IsSatisfiable)
    (good : ∀ {V : Type} (G : SimpleGraph V), Erasure.Satisfies G T → Erasure.Good G) :
    IsModelCompanion theory (Erasure.theory T) := by
  apply modelCompanion_of_age _ Set.subset_union_left (erased_satisfiable T simple sat good)
  intro V W _ _ G H hG hH X fin K
  exact age_iff_erased G H T good hH K hG

/-- The assumptions refer only to the auxiliary theory. -/
theorem triangle_modelCompanion {L : Language.{0,0}} [∀ n, Encodable (L.Relations n)]
    [L.IsRelational] (S : L.Theory) (sat : S.IsSatisfiable)
    (large : ∀ (X : Type) [L.Structure X], X ⊨ S → Infinite X) :
    IsModelCompanion theory (Erasure.theory (TriangleGraph.theory S)) := by
  apply erasure_modelCompanion
  · exact fun _ h => .inl (.inl (.inl h))
  · exact (theory_isSatisfiable_iff S (fun X _ => large X X.is_model)).mpr sat
  · exact fun G => Erasure.good_triangle S large G

/-- Already the theory of all triangle-free simple graphs has this
model companion, independently of the satisfiability of the coding. -/
theorem triangleFree_modelCompanion :
    IsModelCompanion theory (simpleAxioms ∪ {noTriangles}) := by
  refine ⟨fun _ _ f => modelComplete f, ?_, ?_⟩
  · obtain ⟨N⟩ := isSatisfiable
    intro M
    apply transfer Set.subset_union_left simple_subset M N M.is_model N.is_model
    intro G H hG hH X fin K emb
    obtain ⟨f⟩ := emb
    apply (age H K hH).mpr
    let := model G
    have gfree : ∀ x y z, ¬ Tri G x y z := by
      unfold Erasure.Satisfies at hG
      rw [Theory.model_union_iff, Theory.model_singleton_iff, realize_noTriangles] at hG
      exact hG.2
    intro x y z t
    exact gfree (f x) (f y) (f z)
      ⟨f.map_rel_iff.mpr t.1, f.map_rel_iff.mpr t.2.1, f.map_rel_iff.mpr t.2.2⟩
  · intro M
    exact ⟨M.subtheoryModel Set.subset_union_left, ⟨FirstOrder.Language.Embedding.refl lang M⟩⟩

/-- Satisfiability is necessary too. A model of the companion embeds into
an erased model, whose reconstruction is a model of the triangle theory. -/
theorem triangle_modelCompanion_iff {L : Language.{0,0}} [∀ n, Encodable (L.Relations n)]
    [L.IsRelational] (S : L.Theory)
    (large : ∀ (X : Type) [L.Structure X], X ⊨ S → Infinite X) :
    IsModelCompanion theory (Erasure.theory (TriangleGraph.theory S)) ↔ S.IsSatisfiable := by
  refine ⟨fun h => ?_, fun sat => triangle_modelCompanion S sat large⟩
  obtain ⟨M, _⟩ := h.intoOriginal isSatisfiable.some
  obtain ⟨J, _, hJ, _⟩ := Erasure.models_are_graphs _ M M.is_model
  apply (theory_isSatisfiable_iff S (fun X _ => large X X.is_model)).mp
  exact ⟨{ Carrier := M, struc := model (Erasure.restore J), is_model := hJ }⟩

/-- No erased model is itself a Henson model. The two independent centers
from the erasure obstruction cannot acquire a common neighbor internally. -/
theorem not_erased (T : lang.Theory)
    (good : ∀ {V : Type} (G : SimpleGraph V), Erasure.Satisfies G T → Erasure.Good G)
    (M : Theory.ModelType.{0,0,0} (Erasure.theory T)) : ¬ M ⊨ theory := by
  obtain ⟨G, eq, hG, he⟩ := Erasure.models_are_graphs T M M.is_model
  have goodG := good _ hG
  intro h
  have h' : Erasure.Satisfies G theory := by
    unfold Erasure.Satisfies
    rwa [eq]
  have ext := ((model_iff G).mp h').2
  exact Erasure.not_henson goodG (by rwa [he])

/-- A model-complete theory inherits the universal-existential sentences
of its companion by composing the embeddings in the two directions. -/
theorem of_elem_return {T : lang.Theory} (comp : IsModelCompanion theory T)
    (elem : ∀ (M N : Theory.ModelType.{0,0,0} T) (f : M ↪[lang] N),
      ∃ e : M ↪ₑ[lang] N, e.toEmbedding = f)
    (M : Theory.ModelType.{0,0,0} T) : M ⊨ theory := by
  obtain ⟨N, ⟨i⟩⟩ := comp.intoCompanion M
  obtain ⟨P, ⟨j⟩⟩ := comp.intoOriginal N
  obtain ⟨e, he⟩ := elem M P (j.comp i)
  rw [Theory.model_iff]
  intro σ hσ
  obtain ⟨n, ψ, hex, rfl⟩ := theory_forall_exists hσ
  have hN : N ⊨ ψ.alls := Theory.realize_sentence_of_mem theory hσ
  rw [Sentence.Realize, BoundedFormula.realize_alls] at hN ⊢
  intro x
  apply (e.map_boundedFormula ψ default x).mp
  have eq : (e : M → P) = j ∘ i := congrArg (fun f : M ↪[lang] P => (f : M → P)) he
  rw [eq, Function.comp_assoc, Function.comp_assoc,
    Subsingleton.elim (i ∘ (default : Empty → M)) (default : Empty → N)]
  exact hex.realize_embedding j (hN (i ∘ x))

/-- The companion is proper. In particular there is a nonelementary
embedding between models of the erased theory. -/
theorem erasure_not_modelComplete (T : lang.Theory) (simple : simpleAxioms ⊆ T)
    (sat : T.IsSatisfiable)
    (good : ∀ {V : Type} (G : SimpleGraph V), Erasure.Satisfies G T → Erasure.Good G) :
    ¬ ∀ (M N : Theory.ModelType.{0,0,0} (Erasure.theory T)) (f : M ↪[lang] N),
      ∃ e : M ↪ₑ[lang] N, e.toEmbedding = f := by
  intro elem
  obtain ⟨M⟩ := erased_satisfiable T simple sat good
  exact not_erased T good M (of_elem_return (erasure_modelCompanion T simple sat good) elem M)

end Henson

end VCSimpler.FO.TriangleGraph

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph

/-- For the concrete erasure, the only remaining hypothesis is consistency
of the auxiliary axioms. -/
theorem erasedGraph_modelCompanion_iff :
    IsModelCompanion Henson.theory (Erasure.theory graphTheory) ↔ theory.IsSatisfiable :=
  Henson.triangle_modelCompanion_iff theory infinite

theorem erasedGraph_modelCompanion (sat : theory.IsSatisfiable) :
    IsModelCompanion Henson.theory (Erasure.theory graphTheory) :=
  erasedGraph_modelCompanion_iff.mpr sat

theorem erasedGraph_universal_iff (sat : theory.IsSatisfiable) {σ : HubFormulas.lang.Sentence}
    (h : σ.IsUniversal) : Erasure.theory graphTheory ⊨ᵇ σ ↔ Henson.theory ⊨ᵇ σ :=
  ((erasedGraph_modelCompanion sat).universal_iff h).symm

/-- The erased graph theory admits
a graph embedding between models that fails to be elementary. -/
theorem erasedGraph_nonelementary_embedding (sat : theory.IsSatisfiable) :
    ∃ (M N : Theory.ModelType.{0,0,0} (Erasure.theory graphTheory))
      (f : M ↪[HubFormulas.lang] N), ¬ ∃ e : M ↪ₑ[HubFormulas.lang] N, e.toEmbedding = f := by
  have h := Henson.erasure_not_modelComplete graphTheory
    (fun _ h => .inl (.inl (.inl h)))
    ((theory_isSatisfiable_iff theory (fun X _ => infinite X X.is_model)).mpr sat)
    (fun G => Erasure.good_triangle theory infinite G)
  exact not_forall.mp h |>.imp fun _ h => (not_forall.mp h).imp fun _ h => not_forall.mp h

end VCSimpler.FO.Auxiliary
