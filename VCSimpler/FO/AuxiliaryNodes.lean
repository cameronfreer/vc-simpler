module

public import VCSimpler.FO.AuxiliaryOrder

/-! # Parents and similarities in S1

The index of a parent relation is the level of the target in Lean's indexing.
Similarity is defined only off the diagonal. Equal parents thus impose no
upper bound on the similarity of their children.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

def parentSymbol (n : ℕ) : lang.Relations 2 :=
  ⟨⟨n+2, Sum.inr SignedCode.Transition.parent⟩, rfl⟩

def similaritySymbol : ℕ → lang.Relations 3
  | 0 => ⟨⟨1, UnsignedCode.Level.similarity⟩, rfl⟩
  | n+1 => ⟨⟨n+2, Sum.inl UnsignedCode.Level.similarity⟩, rfl⟩

variable {M : Type*} [lang.Structure M]

def Parent (n : ℕ) (x y : M) := RelMap (parentSymbol n) ![x, y]
def Similarity (n : ℕ) (x y z : M) := RelMap (similaritySymbol n) ![x, y, z]

/-- The unmarked node rules. The order axioms are imposed separately.
On the ordered sort, forbidding a strict drop expresses a weak lower bound. -/
structure NodeLaws (M : Type*) [lang.Structure M] : Prop where
  parent_typed : ∀ n (x p : M), Parent n x p → Node (n+1) x ∧ Node n p
  parent : ∀ n (x : M), Node (n+1) x → ∃! p, Parent n x p
  similarity_typed : ∀ n (x y u : M), Similarity n x y u →
    Node n x ∧ Node n y ∧ x ≠ y ∧ InOrder u
  similarity : ∀ n (x y : M), Node n x → Node n y → x ≠ y → ∃! u, Similarity n x y u
  symm : ∀ n (x y u : M), Similarity n x y u → Similarity n y x u
  floor : ∀ n (x y u t : M), Similarity n x y u → Threshold 0 t → ¬ Below u t
  ultrametric : ∀ n (x y z u v w : M), Similarity n x y u → Similarity n y z v →
    Similarity n x z w → ¬ (Below w u ∧ Below w v)
  monotone : ∀ n (x y p q u v : M), Parent n x p → Parent n y q →
    Similarity (n+1) x y u → Similarity n p q v → ¬ Below v u

/-- At index n the parent clauses govern children one level above Node n.
All other clauses on a single level govern Node n itself. -/
inductive NodeClause where
  | parentTyped (n : ℕ)
  | parentExists (n : ℕ)
  | parentUnique (n : ℕ)
  | similarityTyped (n : ℕ)
  | similarityExists (n : ℕ)
  | similarityUnique (n : ℕ)
  | symmetry (n : ℕ)
  | floor (n : ℕ)
  | ultrametric (n : ℕ)
  | monotone (n : ℕ)

namespace NodeClause

open OrderClause (unary lt eq ord unary_qf lt_qf eq_qf)

variable {k : ℕ}

def node (n : ℕ) (i : Fin k) := unary (SortTag.nodes n).symbol i

def parent (n : ℕ) (i j : Fin k) : lang.BoundedFormula Empty k :=
  (parentSymbol n).boundedFormula₂ (.var (.inr i)) (.var (.inr j))

def ternary (r : lang.Relations 3) (i j l : Fin k) : lang.BoundedFormula Empty k :=
  r.boundedFormula ![.var (.inr i), .var (.inr j), .var (.inr l)]

def sim (n : ℕ) (i j l : Fin k) := ternary (similaritySymbol n) i j l

theorem realize_ternary (r : lang.Relations 3) (i j l : Fin k)
    (v : Empty → M) (xs : Fin k → M) :
    (ternary r i j l).Realize v xs ↔ RelMap r ![xs i, xs j, xs l] := by
  rw [ternary, BoundedFormula.realize_rel, iff_eq_eq]
  refine congrArg (RelMap r) (funext ?_)
  intro a
  fin_cases a <;> rfl

/-- Each clause specifies its universal prefix length and the remaining formula.
Only the two existence clauses need an existential quantifier. -/
def body : NodeClause → Σ k, lang.BoundedFormula Empty k
  | .parentTyped n => ⟨2, parent n 0 1 ⟹ (node (n+1) 0 ⊓ node n 1)⟩
  | .parentExists n => ⟨1, ∃' (node (n+1) 0 ⟹ parent n 0 1)⟩
  | .parentUnique n => ⟨3, parent n 0 1 ⟹ parent n 0 2 ⟹ eq 1 2⟩
  | .similarityTyped n =>
    ⟨3, sim n 0 1 2 ⟹ (node n 0 ⊓ (node n 1 ⊓ ((eq 0 1).not ⊓ ord 2)))⟩
  | .similarityExists n =>
    ⟨2, ∃' ((node n 0 ⊓ (node n 1 ⊓ (eq 0 1).not)) ⟹ sim n 0 1 2)⟩
  | .similarityUnique n => ⟨4, sim n 0 1 2 ⟹ sim n 0 1 3 ⟹ eq 2 3⟩
  | .symmetry n => ⟨3, sim n 0 1 2 ⟹ sim n 1 0 2⟩
  | .floor n => ⟨4, sim n 0 1 2 ⟹ unary (thresholdSymbol 0) 3 ⟹ (lt 2 3).not⟩
  | .ultrametric n =>
    ⟨6, sim n 0 1 3 ⟹ sim n 1 2 4 ⟹ sim n 0 2 5 ⟹ (lt 5 3 ⊓ lt 5 4).not⟩
  | .monotone n =>
    ⟨6, parent n 0 2 ⟹ parent n 1 3 ⟹ sim (n+1) 0 1 4 ⟹ sim n 2 3 5 ⟹ (lt 5 4).not⟩

def sentence (c : NodeClause) : lang.Sentence := c.body.2.alls

/-- A finite similarity on the diagonal is forbidden by typing. The last two
clauses compare only finite values, since a diagonal on the left of either
inequality makes it automatic and repeated inputs on the right give equality. -/
def Holds (M : Type*) [lang.Structure M] : NodeClause → Prop
  | .parentTyped n => ∀ x y : M, Parent n x y → Node (n+1) x ∧ Node n y
  | .parentExists n => ∀ x : M, Node (n+1) x → ∃ y, Parent n x y
  | .parentUnique n => ∀ x y z : M, Parent n x y → Parent n x z → y = z
  | .similarityTyped n =>
    ∀ x y u : M, Similarity n x y u → Node n x ∧ Node n y ∧ x ≠ y ∧ InOrder u
  | .similarityExists n =>
    ∀ x y : M, Node n x → Node n y → x ≠ y → ∃ u, Similarity n x y u
  | .similarityUnique n =>
    ∀ x y u v : M, Similarity n x y u → Similarity n x y v → u = v
  | .symmetry n => ∀ x y u : M, Similarity n x y u → Similarity n y x u
  | .floor n => ∀ x y u t : M, Similarity n x y u → Threshold 0 t → ¬ Below u t
  | .ultrametric n =>
    ∀ x y z u v w : M, Similarity n x y u → Similarity n y z v →
      Similarity n x z w → ¬ (Below w u ∧ Below w v)
  | .monotone n =>
    ∀ x y p q u v : M, Parent n x p → Parent n y q →
      Similarity (n+1) x y u → Similarity n p q v → ¬ Below v u

omit [lang.Structure M] in
private theorem guarded (x : M) (P : Prop) (Q : M → Prop) :
    (∃ y, P → Q y) ↔ (P → ∃ y, Q y) := by
  constructor
  · rintro ⟨y, hy⟩ hp
    exact ⟨y, hy hp⟩
  · intro h
    by_cases hp : P
    · obtain ⟨y, hy⟩ := h hp
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun p => (hp p).elim⟩

theorem realize_iff (M : Type*) [lang.Structure M] (c : NodeClause) :
    M ⊨ c.sentence ↔ Holds M c := by
  cases c <;> simp only [sentence, body, BoundedFormula.alls, Holds, Sentence.Realize,
    Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_inf,
    node, parent, sim, realize_ternary, ord, unary, lt, eq, BoundedFormula.realize_rel₁,
    BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
  all_goals try exact Iff.rfl
  · rename_i n
    exact forall_congr' fun x => guarded x (Node (n+1) x) (Parent n x)
  · rename_i n
    exact forall₂_congr fun x y =>
      (guarded x (Node n x ∧ Node n y ∧ x ≠ y) (Similarity n x y)).trans (by simp only [and_imp])

theorem parent_qf (n : ℕ) (i j : Fin k) : (parent n i j).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem ternary_qf (r : lang.Relations 3) (i j l : Fin k) : (ternary r i j l).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem forall_exists (c : NodeClause) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ c.sentence = ψ.alls := by
  refine ⟨_, c.body.2, ?_, rfl⟩
  cases c <;> simp only [body, node, sim, ord]
  all_goals try apply BoundedFormula.IsExistential.ex
  all_goals apply BoundedFormula.IsQF.isExistential
  all_goals
    repeat' first
      | apply parent_qf
      | apply ternary_qf
      | apply unary_qf
      | apply lt_qf
      | apply eq_qf
      | apply BoundedFormula.IsQF.inf
      | apply BoundedFormula.IsQF.not
      | apply BoundedFormula.IsQF.imp

end NodeClause

def nodeTheory : lang.Theory := Set.range NodeClause.sentence

theorem nodeTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ nodeTheory) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨c, rfl⟩ := h
  exact c.forall_exists

theorem model_node_iff (M : Type*) [lang.Structure M] :
    M ⊨ nodeTheory ↔ NodeLaws M := by
  simp only [Theory.model_iff, nodeTheory, Set.forall_mem_range, NodeClause.realize_iff]
  constructor
  · intro h
    refine ⟨fun n => h (.parentTyped n), ?_, fun n => h (.similarityTyped n), ?_,
      fun n => h (.symmetry n), fun n => h (.floor n), fun n => h (.ultrametric n),
      fun n => h (.monotone n)⟩
    · intro n x hx
      obtain ⟨p, hp⟩ := h (.parentExists n) x hx
      exact ⟨p, hp, fun q hq => h (.parentUnique n) x q p hq hp⟩
    · intro n x y hx hy ne
      obtain ⟨u, hu⟩ := h (.similarityExists n) x y hx hy ne
      exact ⟨u, hu, fun v hv => h (.similarityUnique n) x y v u hv hu⟩
  · intro h c
    cases c with
    | parentTyped n => exact h.parent_typed n
    | parentExists n => exact fun x hx => (h.parent n x hx).exists
    | parentUnique n =>
      exact fun x p q hp hq => (h.parent n x (h.parent_typed n x p hp).1).unique hp hq
    | similarityTyped n => exact h.similarity_typed n
    | similarityExists n => exact fun x y hx hy ne => (h.similarity n x y hx hy ne).exists
    | similarityUnique n =>
      intro x y u v hu hv
      obtain ⟨hx, hy, ne, _⟩ := h.similarity_typed n x y u hu
      exact (h.similarity n x y hx hy ne).unique hu hv
    | symmetry n => exact h.symm n
    | floor n => exact h.floor n
    | ultrametric n => exact h.ultrametric n
    | monotone n => exact h.monotone n

end VCSimpler.FO.Auxiliary
