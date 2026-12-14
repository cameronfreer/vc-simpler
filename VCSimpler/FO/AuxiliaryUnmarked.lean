module

public import VCSimpler.FO.AuxiliaryChain

/-! # The unmarked limit through arbitrarily high finite diagrams -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {A B : Type} [lang.Structure A] [lang.Structure B] {h : ℕ}

theorem map_unary (e : A ↪[lang] B) (r : lang.Relations 1) (a : A) :
    RelMap r ![e a] ↔ RelMap r ![a] := by
  rw [← e.map_rel r ![a] ]
  have eq : e ∘ ![a] = ![e a] := by funext i; fin_cases i; rfl
  rw [eq]

theorem map_below (e : A ↪[lang] B) (a b : A) : Below (e a) (e b) ↔ Below a b := by
  unfold Below
  rw [← e.map_rel ltSymbol ![a,b] ]
  have eq : e ∘ ![a,b] = ![e a,e b] := by funext i; fin_cases i <;> rfl
  rw [eq]

/-- Finite starting structures need one node on each retained level. -/
structure Stage (h : ℕ) where
  A : Type
  [finite : Finite A]
  [str : lang.Structure A]
  good : Good h A
  populated : ∀ i < h, ∃ x : A, Node i x

attribute [instance] Stage.finite Stage.str

def stages (h : ℕ) : Family where
  Index := Stage h
  obj := Stage.A
  inh i := (i.good.laws.order.singleton 0 (Nat.zero_le h)).exists.nonempty

def Stage.extend (a : Stage h) {B : Type} [Finite B] [lang.Structure B]
    (b : Good h B) (e : a.A ↪[lang] B) : Stage h where
  A := B
  good := b
  populated i hi := by
    obtain ⟨x, hx⟩ := a.populated i hi
    exact ⟨e x, (map_unary e _ x).mpr hx⟩

/-- One can insert a point in any prescribed order gap or beyond either
end. This requirement involves no choices of maps or of new vertices. -/
structure OrderSteps : Prop where
  between : ∀ {h : ℕ} {A : Type} [Finite A] [lang.Structure A], Good h A →
    ∀ x y : A, Below x y → ∃ (B : Type) (_ : Finite B) (_ : lang.Structure B),
      Good h B ∧ ∃ (e : A ↪[lang] B) (z : B), Below (e x) z ∧ Below z (e y)
  lower : ∀ {h : ℕ} {A : Type} [Finite A] [lang.Structure A], Good h A →
    ∀ x : A, InOrder x → ∃ (B : Type) (_ : Finite B) (_ : lang.Structure B),
      Good h B ∧ ∃ (e : A ↪[lang] B) (z : B), Below z (e x)
  upper : ∀ {h : ℕ} {A : Type} [Finite A] [lang.Structure A], Good h A →
    ∀ x : A, InOrder x → ∃ (B : Type) (_ : Finite B) (_ : lang.Structure B),
      Good h B ∧ ∃ (e : A ↪[lang] B) (z : B), Below (e x) z

theorem dense_between (s : OrderSteps) (h : ℕ) :
    (stages h).Dense OrderClause.dense.sentence := by
  let r : Request OrderClause.dense.sentence := {
    Params := Fin 2
    solved := fun {A} _ v => Below (v 0) (v 1) → ∃ z : A, Below (v 0) z ∧ Below z (v 1)
    mono := by
      intro A B _ _ f v ht lt
      obtain ⟨z, x, y⟩ := ht ((map_below f _ _).mp lt)
      exact ⟨f z, (map_below f _ _).mpr x, (map_below f _ _).mpr y⟩
    iff_all := by
      intro A _
      rw [OrderClause.realize_iff]
      exact ⟨fun t v => t _ _, fun t x y => t ![x,y]⟩ }
  refine ⟨r, ?_⟩
  intro a v
  change Stage h at a
  change Fin 2 → a.A at v
  by_cases lt : Below (v 0) (v 1)
  · obtain ⟨B, b, m, g, e, z, hz⟩ := s.between a.good _ _ lt
    exact ⟨a.extend g e, e, fun _ => ⟨z,hz⟩⟩
  · exact ⟨a, Embedding.refl lang a.A, fun q => (lt q).elim⟩

theorem dense_lower (s : OrderSteps) (h : ℕ) :
    (stages h).Dense OrderClause.noMin.sentence := by
  let r : Request OrderClause.noMin.sentence := {
    Params := Unit
    solved := fun {A} _ v => InOrder (v ()) → ∃ z : A, Below z (v ())
    mono := by
      intro A B _ _ f v ht ho
      obtain ⟨z, hz⟩ := ht ((map_unary f _ _).mp ho)
      exact ⟨f z, (map_below f _ _).mpr hz⟩
    iff_all := by
      intro A _
      rw [OrderClause.realize_iff]
      exact ⟨fun t v => t _, fun t x => t (fun _ => x)⟩ }
  refine ⟨r, ?_⟩
  intro a v
  change Stage h at a
  change Unit → a.A at v
  by_cases ho : InOrder (v ())
  · obtain ⟨B, b, m, g, e, z, hz⟩ := s.lower a.good _ ho
    exact ⟨a.extend g e, e, fun _ => ⟨z,hz⟩⟩
  · exact ⟨a, Embedding.refl lang a.A, fun q => (ho q).elim⟩

theorem dense_upper (s : OrderSteps) (h : ℕ) :
    (stages h).Dense OrderClause.noMax.sentence := by
  let r : Request OrderClause.noMax.sentence := {
    Params := Unit
    solved := fun {A} _ v => InOrder (v ()) → ∃ z : A, Below (v ()) z
    mono := by
      intro A B _ _ f v ht ho
      obtain ⟨z, hz⟩ := ht ((map_unary f _ _).mp ho)
      exact ⟨f z, (map_below f _ _).mpr hz⟩
    iff_all := by
      intro A _
      rw [OrderClause.realize_iff]
      exact ⟨fun t v => t _, fun t x => t (fun _ => x)⟩ }
  refine ⟨r, ?_⟩
  intro a v
  change Stage h at a
  change Unit → a.A at v
  by_cases ho : InOrder (v ())
  · obtain ⟨B, b, m, g, e, z, hz⟩ := s.upper a.good _ ho
    exact ⟨a.extend g e, e, fun _ => ⟨z,hz⟩⟩
  · exact ⟨a, Embedding.refl lang a.A, fun q => (ho q).elim⟩

/-- Apply the finite amalgamation step only when the antecedent of S5
holds. Quantifier-free preservation handles the other tuples. -/
theorem dense_s5 (am : Amalgamation) {I U X : Type} [Finite I] [Finite U] [Finite X]
    (q : ExtensionRequest I U X) (legal : q.Legal MapBlockLaws) (bound : q.height ≤ h) :
    (stages h).Dense q.sentence := by
  let r : Request q.sentence := {
    Params := U ⊕ X
    solved := fun {A} _ v => ∃ y : A, q.matrix.Realize (Sum.elim v (fun _ => y))
    mono := by
      rintro A B _ _ f v ⟨y,hy⟩
      have p := (q.matrix_qf.realize_embedding f (xs := default)
        (v := Sum.elim v (fun _ => y))).mpr hy
      rw [Subsingleton.elim (f ∘ (default : Fin 0 → A)) (default : Fin 0 → B),
        show f ∘ Sum.elim v (fun _ : Unit => y) =
          Sum.elim (f ∘ v) (fun _ => f y) by funext z; cases z <;> rfl] at p
      exact ⟨f y,p⟩
    iff_all := by
      intro A _
      unfold ExtensionRequest.sentence
      rw [ExtensionRequest.realize_bindOne] }
  refine ⟨r, ?_⟩
  intro a v
  change Stage h at a
  change U ⊕ X → a.A at v
  let u := v ∘ Sum.inl
  let x := v ∘ Sum.inr
  have split : v = Sum.elim u x := by funext z; cases z <;> rfl
  rw [split]
  by_cases p : q.Ordered u ∧ (∀ i, InSort (q.sort (.inl i)) (x i)) ∧
      q.root.Matches (Sum.elim (u ∘ q.old) x)
  · obtain ⟨B,b,m,g,e,y,hy⟩ := am a.good q legal bound u x p.1 p.2.1 p.2.2
    refine ⟨a.extend g e, e, y, ?_⟩
    have eq : e ∘ Sum.elim u x = Sum.elim (e ∘ u) (e ∘ x) := by funext z; cases z <;> rfl
    change q.matrix.Realize (Sum.elim (e ∘ Sum.elim u x) (fun _ => y))
    rw [eq, q.realize_matrix]
    exact fun _ => hy
  · obtain ⟨z, _⟩ := (a.good.laws.order.singleton 0 (Nat.zero_le _)).exists
    exact ⟨a, Embedding.refl lang a.A, z, (q.realize_matrix u x z).mpr fun t => (p t).elim⟩

/-- Populate each node level so marks can later be chosen along an
arbitrarily long finite path. -/
def nodeExists (i : ℕ) : lang.Sentence :=
  (OrderClause.unary (SortTag.nodes i).symbol (0 : Fin 1)).ex

theorem realize_nodeExists (i : ℕ) : A ⊨ nodeExists i ↔ ∃ x : A, Node i x := by
  simp only [nodeExists, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    OrderClause.unary, BoundedFormula.realize_rel₁, Term.realize_var, Sum.elim_inr]
  rfl

noncomputable def reductTheory : lang.Theory :=
  orderTheory ∪ nodeTheory ∪ weightTheory ∪ rowTypingTheory ∪ tableTheory admitted ∪
    mapTheory ∪ mapWeightTheory ∪ mapBlockTheory ∪ legalExtensionTheory MapBlockLaws ∪
      Set.range nodeExists

structure ReductLaws (A : Type) [lang.Structure A] : Prop where
  order : OrderLaws A
  nodes : NodeLaws A
  weights : WeightLaws A
  typing : RowTyping A
  tables : TableLaws admitted A
  maps : ∀ n [NeZero n], MapLaws n A
  mapWeights : ∀ n [NeZero n], MapWeightLaws n A
  blocks : ∀ n [NeZero n], MapBlockLaws n A
  extend : ∀ (I U X : Type) [Finite I] [Finite U] [Finite X] (q : ExtensionRequest I U X),
    q.Legal MapBlockLaws → q.Holds A
  populated : ∀ i, ∃ x : A, Node i x

theorem reduct_laws (sat : A ⊨ reductTheory) : ReductLaws A := by
  simp only [reductTheory, Theory.model_union_iff, model_order_iff, model_node_iff,
    model_weight_iff, model_rowTyping_iff, model_table_iff, model_map_iff,
    model_mapWeight_iff, model_mapBlock_iff, model_legalExtension_iff] at sat
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨o,n⟩,w⟩,t⟩,b⟩,m⟩,mw⟩,mb⟩,e⟩,p⟩ := sat
  exact ⟨o,n,w,t,b,m,mw,mb,e,fun i => (realize_nodeExists i).mp
    (((Theory.model_iff _).mp p) _ (Set.mem_range_self i))⟩

theorem order_dense (gaps : OrderSteps) (c : OrderClause) :
    ∃ n, ∀ h ≥ n, (stages h).Dense c.sentence := by
  have base (n : ℕ) (ok : ∀ h ≥ n, ∀ a : Stage h, c.Holds a.A) :
      ∃ n, ∀ h ≥ n, (stages h).Dense c.sentence :=
    ⟨n, fun h le => (stages h).dense_of_models c.forall_exists
      (fun a => (OrderClause.realize_iff _ c).mpr (ok h le a))⟩
  cases c with
  | dense => exact ⟨0,fun h _ => dense_between gaps h⟩
  | noMin => exact ⟨0,fun h _ => dense_lower gaps h⟩
  | noMax => exact ⟨0,fun h _ => dense_upper gaps h⟩
  | separate s t ne => exact base 0 fun _ _ a => a.good.laws.order.disjoint s t ne
  | typed => exact base 0 fun _ _ a => a.good.laws.order.typed
  | irrefl => exact base 0 fun _ _ a => a.good.laws.order.irrefl
  | trans => exact base 0 fun _ _ a => a.good.laws.order.trans
  | linear => exact base 0 fun _ _ a => a.good.laws.order.linear
  | thresholdMem i => exact base 0 fun _ _ a => a.good.laws.order.threshold_mem i
  | existsValue i => exact base i fun _ le a => (a.good.laws.order.singleton i le).exists
  | uniqueValue i => exact base i fun _ le a _ _ => (a.good.laws.order.singleton i le).unique
  | increasing i => exact base (i+1) fun _ le a => a.good.laws.order.increasing i le

theorem eventually_dense (gaps : OrderSteps) (am : Amalgamation)
    (σ : lang.Sentence) (hs : σ ∈ reductTheory) :
    ∃ n, ∀ h ≥ n, (stages h).Dense σ := by
  rcases hs with (((((((((ord | nd) | wt) | ty) | tab) | mp) | mw) | mb) | ext) | pop)
  · obtain ⟨c,rfl⟩ := ord
    exact order_dense gaps c
  · exact ⟨0,fun h _ => (stages h).dense_of_models (nodeTheory_forall_exists nd) fun (a : Stage h) =>
      (Theory.model_iff _).mp ((model_node_iff a.A).mpr a.good.laws.nodes) _ nd⟩
  · exact ⟨0,fun h _ => (stages h).dense_of_models (weightTheory_forall_exists wt) fun (a : Stage h) =>
      (Theory.model_iff _).mp ((model_weight_iff a.A).mpr a.good.laws.weights) _ wt⟩
  · exact ⟨0,fun h _ => (stages h).dense_of_models (rowTypingTheory_forall_exists ty) fun (a : Stage h) =>
      (Theory.model_iff _).mp ((model_rowTyping_iff a.A).mpr a.good.laws.typing) _ ty⟩
  · exact ⟨0,fun h _ => (stages h).dense_of_models (tableTheory_forall_exists tab) fun (a : Stage h) =>
      (Theory.model_iff _).mp ((model_table_iff _ a.A).mpr a.good.laws.tables) _ tab⟩
  · obtain ⟨n, hn, m⟩ := Set.mem_iUnion₂.mp mp
    exact ⟨n+1,fun h le => (stages h).dense_of_models (mapTheory_forall_exists mp) fun (a : Stage h) =>
      (Theory.model_iff _).mp ((MapClause.model_iff n a.A).mpr (a.good.laws.maps _ le)) _ m⟩
  · obtain ⟨n, hn, rfl⟩ := mw
    exact ⟨n+1,fun h le => (stages h).dense_of_models
      (mapWeightTheory_forall_exists ⟨n, hn, rfl⟩) fun (a : Stage h) =>
        (MapWeightClause.realize_iff n a.A).mpr (a.good.laws.mapWeights _ le)⟩
  · obtain ⟨n, hn, rfl⟩ := mb
    exact ⟨n+1,fun h le => (stages h).dense_of_models
      (mapBlockTheory_forall_exists ⟨n, hn, rfl⟩) fun (a : Stage h) =>
        (BlockClause.realize_iff n a.A).mpr (a.good.laws.blocks _ le)⟩
  · obtain ⟨I,U,X,fi,fu,fx,q,l,rfl⟩ := ext
    exact ⟨q.height,fun _ le => dense_s5 am q l le⟩
  · obtain ⟨i,rfl⟩ := pop
    refine ⟨i+1,fun h le => (stages h).dense_of_models ?_
      (fun (a : Stage h) => (realize_nodeExists (A := a.A) i).mpr (a.populated i le))⟩
    exact ⟨0, _, (OrderClause.unary_qf (SortTag.nodes i).symbol (0 : Fin 1)).isExistential.ex,rfl⟩

theorem reduct_satisfiable (seed : ∀ h, 0 < h → Stage h) (gaps : OrderSteps)
    (am : Amalgamation) : reductTheory.IsSatisfiable :=
  Family.compact stages seed reductTheory (eventually_dense gaps am)

end VCSimpler.FO.Auxiliary.Construction
