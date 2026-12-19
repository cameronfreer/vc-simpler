module

public import VCSimpler.FO.UnsignedCode
public import Mathlib.ModelTheory.Complexity

/-! # The sorts and ordered thresholds of the auxiliary theory

The level index in `SortTag.nodes n` and `SortTag.vertices n` denotes level
n + 1. Threshold indices are unshifted. No sentence requires the unary
sorts to exhaust the universe.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

abbrev lang := UnsignedCode.ForRule.language .factorial

theorem countable_language : Countable (Σ k, lang.Relations k) :=
  UnsignedCode.ForRule.countable_language .factorial

inductive SortTag where
  | order
  | nodes (n : ℕ)
  | vertices (n : ℕ)
  deriving DecidableEq

def SortTag.symbol : SortTag → lang.Relations 1
  | .order => ⟨⟨0, SignedCode.Base.order⟩, rfl⟩
  | .nodes 0 => ⟨⟨1, UnsignedCode.Level.nodes⟩, rfl⟩
  | .nodes (n+1) => ⟨⟨n+2, Sum.inl UnsignedCode.Level.nodes⟩, rfl⟩
  | .vertices 0 => ⟨⟨1, UnsignedCode.Level.vertices⟩, rfl⟩
  | .vertices (n+1) => ⟨⟨n+2, Sum.inl UnsignedCode.Level.vertices⟩, rfl⟩

def ltSymbol : lang.Relations 2 := ⟨⟨0, SignedCode.Base.lt⟩, rfl⟩

def thresholdSymbol : ℕ → lang.Relations 1
  | 0 => ⟨⟨0, SignedCode.Base.initial⟩, rfl⟩
  | 1 => ⟨⟨1, UnsignedCode.Level.constant⟩, rfl⟩
  | n+2 => ⟨⟨n+2, Sum.inl UnsignedCode.Level.constant⟩, rfl⟩

variable {M : Type*} [lang.Structure M]

def InSort (s : SortTag) (x : M) := RelMap s.symbol ![x]

abbrev InOrder (x : M) := InSort .order x
abbrev Node (n : ℕ) (x : M) := InSort (.nodes n) x
abbrev Vertex (n : ℕ) (x : M) := InSort (.vertices n) x

def Below (x y : M) := RelMap ltSymbol ![x, y]
def Threshold (n : ℕ) (x : M) := RelMap (thresholdSymbol n) ![x]

/-- Semantic form of the sort and order clauses, including the typing of
both arguments of the strict order and of every singleton predicate. -/
structure OrderLaws (M : Type*) [lang.Structure M] : Prop where
  disjoint : ∀ s t, s ≠ t → ∀ x : M, InSort s x → ¬ InSort t x
  typed : ∀ x y : M, Below x y → InOrder x ∧ InOrder y
  irrefl : ∀ x : M, ¬ Below x x
  trans : ∀ x y z : M, Below x y → Below y z → Below x z
  linear : ∀ x y : M, InOrder x → InOrder y → x = y ∨ Below x y ∨ Below y x
  dense : ∀ x y : M, Below x y → ∃ z, Below x z ∧ Below z y
  noMin : ∀ x : M, InOrder x → ∃ y, Below y x
  noMax : ∀ x : M, InOrder x → ∃ y, Below x y
  threshold_mem : ∀ n (x : M), Threshold n x → InOrder x
  singleton : ∀ n, ∃! x : M, Threshold n x
  increasing : ∀ n (x y : M), Threshold n x → Threshold (n+1) y → Below x y

/-- The indices of the sentences. Singleton existence and uniqueness are
separate so the latter is universal. -/
inductive OrderClause where
  | separate (s t : SortTag) (ne : s ≠ t)
  | typed | irrefl | trans | linear | dense | noMin | noMax
  | thresholdMem (n : ℕ)
  | existsValue (n : ℕ)
  | uniqueValue (n : ℕ)
  | increasing (n : ℕ)

namespace OrderClause

variable {k : ℕ}

def unary (r : lang.Relations 1) (i : Fin k) : lang.BoundedFormula Empty k :=
  r.boundedFormula₁ (.var (.inr i))

def ord (i : Fin k) := unary SortTag.order.symbol i

def lt (i j : Fin k) : lang.BoundedFormula Empty k :=
  ltSymbol.boundedFormula₂ (.var (.inr i)) (.var (.inr j))

def eq (i j : Fin k) : lang.BoundedFormula Empty k :=
  Term.bdEqual (.var (.inr i)) (.var (.inr j))

def sentence : OrderClause → lang.Sentence
  | .separate s t _ => ∀' (unary s.symbol 0 ⟹ (unary t.symbol 0).not)
  | .typed => ∀' ∀' (lt 0 1 ⟹ (ord 0 ⊓ ord 1))
  | .irrefl => ∀' (lt 0 0).not
  | .trans => ∀' ∀' ∀' (lt 0 1 ⟹ lt 1 2 ⟹ lt 0 2)
  | .linear => ∀' ∀' (ord 0 ⟹ ord 1 ⟹ (eq 0 1 ⊔ (lt 0 1 ⊔ lt 1 0)))
  | .dense => ∀' ∀' ∃' (lt 0 1 ⟹ (lt 0 2 ⊓ lt 2 1))
  | .noMin => ∀' ∃' (ord 0 ⟹ lt 1 0)
  | .noMax => ∀' ∃' (ord 0 ⟹ lt 0 1)
  | .thresholdMem n => ∀' (unary (thresholdSymbol n) 0 ⟹ ord 0)
  | .existsValue n => ∃' unary (thresholdSymbol n) 0
  | .uniqueValue n => ∀' ∀' (unary (thresholdSymbol n) 0 ⟹ unary (thresholdSymbol n) 1 ⟹ eq 0 1)
  | .increasing n => ∀' ∀' (unary (thresholdSymbol n) 0 ⟹ unary (thresholdSymbol (n+1)) 1 ⟹ lt 0 1)

def Holds (M : Type*) [lang.Structure M] : OrderClause → Prop
  | .separate s t _ => ∀ x : M, InSort s x → ¬ InSort t x
  | .typed => ∀ x y : M, Below x y → InOrder x ∧ InOrder y
  | .irrefl => ∀ x : M, ¬ Below x x
  | .trans => ∀ x y z : M, Below x y → Below y z → Below x z
  | .linear => ∀ x y : M, InOrder x → InOrder y → x = y ∨ Below x y ∨ Below y x
  | .dense => ∀ x y : M, Below x y → ∃ z, Below x z ∧ Below z y
  | .noMin => ∀ x : M, InOrder x → ∃ y, Below y x
  | .noMax => ∀ x : M, InOrder x → ∃ y, Below x y
  | .thresholdMem n => ∀ x : M, Threshold n x → InOrder x
  | .existsValue n => ∃ x : M, Threshold n x
  | .uniqueValue n => ∀ x y : M, Threshold n x → Threshold n y → x = y
  | .increasing n => ∀ x y : M, Threshold n x → Threshold (n+1) y → Below x y

private theorem guard_iff {α : Type*} (x : α) (P : Prop) (Q : α → Prop) :
    (∃ y, P → Q y) ↔ (P → ∃ y, Q y) := by
  constructor
  · rintro ⟨y, h⟩ p
    exact ⟨y, h p⟩
  · intro h
    by_cases p : P
    · obtain ⟨y, hy⟩ := h p
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun hp => (p hp).elim⟩

theorem realize_iff (M : Type*) [lang.Structure M] (c : OrderClause) :
    M ⊨ c.sentence ↔ Holds M c := by
  cases c <;> simp only [sentence, Holds, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_sup, BoundedFormula.realize_inf, ord, unary, lt, eq,
    BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr]
  all_goals try exact Iff.rfl
  · exact forall₂_congr fun x y => guard_iff x (Below x y) (fun z => Below x z ∧ Below z y)
  · exact forall_congr' fun x => guard_iff x (InOrder x) (fun y => Below y x)
  · exact forall_congr' fun x => guard_iff x (InOrder x) (fun y => Below x y)

theorem unary_qf (r : lang.Relations 1) (i : Fin k) : (unary r i).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem lt_qf (i j : Fin k) : (lt i j).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem eq_qf (i j : Fin k) : (eq i j).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

/-- The displayed sentences already have a universal prefix followed by an
existential formula, without a change to an equivalent theory. -/
theorem forall_exists (c : OrderClause) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ c.sentence = ψ.alls := by
  cases c <;> simp only [sentence, ord]
  all_goals first
    | refine ⟨3, _, ?_, rfl⟩
    | refine ⟨2, _, ?_, rfl⟩
    | refine ⟨1, _, ?_, rfl⟩
    | refine ⟨0, _, ?_, rfl⟩
  all_goals try apply BoundedFormula.IsExistential.ex
  all_goals apply BoundedFormula.IsQF.isExistential
  all_goals
    repeat' first
      | apply unary_qf
      | apply lt_qf
      | apply eq_qf
      | apply BoundedFormula.IsQF.inf
      | apply BoundedFormula.IsQF.not
      | apply BoundedFormula.IsQF.sup
      | apply BoundedFormula.IsQF.imp

end OrderClause

def orderTheory : lang.Theory := Set.range OrderClause.sentence

theorem orderTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ orderTheory) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨c, rfl⟩ := h
  exact c.forall_exists

theorem model_order_iff (M : Type*) [lang.Structure M] :
    M ⊨ orderTheory ↔ OrderLaws M := by
  simp only [Theory.model_iff, orderTheory, Set.forall_mem_range, OrderClause.realize_iff]
  constructor
  · intro h
    refine ⟨fun s t ne => h (.separate s t ne), h .typed, h .irrefl, h .trans, h .linear,
      h .dense, h .noMin, h .noMax, fun n => h (.thresholdMem n), ?_, fun n => h (.increasing n)⟩
    intro n
    obtain ⟨x, hx⟩ := h (.existsValue n)
    exact ⟨x, hx, fun y hy => h (.uniqueValue n) y x hy hx⟩
  · intro h c
    cases c with
    | separate s t ne => exact h.disjoint s t ne
    | typed => exact h.typed
    | irrefl => exact h.irrefl
    | trans => exact h.trans
    | linear => exact h.linear
    | dense => exact h.dense
    | noMin => exact h.noMin
    | noMax => exact h.noMax
    | thresholdMem n => exact h.threshold_mem n
    | existsValue n => exact (h.singleton n).exists
    | uniqueValue n => exact fun _ _ hx hy => (h.singleton n).unique hx hy
    | increasing n => exact h.increasing n

namespace OrderLaws

variable (h : OrderLaws M)

/-- The unique representative of the named singleton predicate. -/
noncomputable def value (n : ℕ) : M := (h.singleton n).choose

theorem threshold_value (n : ℕ) : Threshold n (h.value n) :=
  (h.singleton n).choose_spec.1

theorem threshold_iff (n : ℕ) (x : M) : Threshold n x ↔ x = h.value n :=
  ⟨fun hx => (h.singleton n).unique hx (h.threshold_value n),
    fun e => e.symm ▸ h.threshold_value n⟩

theorem value_mem (n : ℕ) : InOrder (h.value n) :=
  h.threshold_mem n _ (h.threshold_value n)

theorem value_lt {m n : ℕ} (lt : m < n) : Below (h.value m) (h.value n) := by
  have step (i : ℕ) := h.increasing i _ _ (h.threshold_value i) (h.threshold_value (i+1))
  induction n, lt using Nat.le_induction with
  | base => exact step m
  | succ n _ ih => exact h.trans _ _ _ ih (step n)

theorem value_lt_iff (m n : ℕ) : Below (h.value m) (h.value n) ↔ m < n := by
  refine ⟨fun lt => ?_, h.value_lt⟩
  rcases lt_trichotomy m n with l | rfl | g
  · exact l
  · exact (h.irrefl _ lt).elim
  · exact (h.irrefl _ (h.trans _ _ _ lt (h.value_lt g))).elim

theorem value_injective : Function.Injective h.value := by
  intro m n eq
  rcases lt_trichotomy m n with lt | e | gt
  · have bad := h.value_lt lt
    rw [eq] at bad
    exact (h.irrefl _ bad).elim
  · exact e
  · have bad := h.value_lt gt
    rw [eq] at bad
    exact (h.irrefl _ bad).elim

include h in
theorem infinite_order : Infinite {x : M // InOrder x} :=
  Infinite.of_injective (fun n : ℕ => (⟨h.value n, h.value_mem n⟩ : {x : M // InOrder x}))
    (fun _ _ e => h.value_injective (congrArg Subtype.val e))

end OrderLaws

theorem infinite_of_model (h : M ⊨ orderTheory) : Infinite M :=
  Infinite.of_injective ((model_order_iff M).mp h).value ((model_order_iff M).mp h).value_injective

end VCSimpler.FO.Auxiliary
