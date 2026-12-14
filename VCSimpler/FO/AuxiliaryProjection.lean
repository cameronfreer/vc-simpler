module

public import VCSimpler.FO.AuxiliaryPaths

/-! # Full balls in the projections of the marks

Level m uses threshold m + 1. To project its marked ball, we need only
one-point extensions in the unmarked language. We follow the successive
ancestors of a chosen center, keeping the same threshold at every step.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {M : Type*} [lang.Structure M]

/-- Ball with center c at threshold t. The diagonal has no finite
similarity value, so it is included separately. -/
def NodeBall (i : ℕ) (c t x : M) : Prop :=
  Node i x ∧ (c = x ∨ ∃ s, Similarity i c x s ∧ (t = s ∨ Below t s))

/-- The unmarked extension needed at a parent level n for a threshold k
above n + 1. Given a child u of c, the other parent x admits a child v
of similarity exactly t to u whenever the parent similarity permits it.
Only the case of distinct parents is required. -/
def ChildClause.Holds (M : Type*) [lang.Structure M] (n k : ℕ) : Prop :=
  ∀ c x u s t : M,
    Parent n u c → Similarity n c x s → Threshold k t → (t = s ∨ Below t s) →
    ∃ v, Parent n v x ∧ Similarity (n+1) u v t

/-- At level n the scheme uses only the thresholds of strictly higher levels. -/
def ChildSupply (M : Type*) [lang.Structure M] : Prop :=
  ∀ n k : ℕ, n+1 < k → ChildClause.Holds M n k

variable {i j m k : ℕ} {c x u t : M}

/-- On the diagonal follow the given child. Off the diagonal use one
unmarked extension, with the order parameter t already fixed. -/
theorem ChildSupply.step (supply : ChildSupply M) (nodes : NodeLaws M)
    (h : i+1 < k) (ht : Threshold k t) (p : Parent i u c) (ball : NodeBall i c t x) :
    ∃ v, Parent i v x ∧ NodeBall (i+1) u t v := by
  rcases ball.2 with rfl | ⟨s, sim, le⟩
  · exact ⟨u, p, (nodes.parent_typed _ _ _ p).1, .inl rfl⟩
  · obtain ⟨v, q, uv⟩ := supply i k h c x u s t p sim ht le
    exact ⟨v, q, (nodes.parent_typed _ _ _ q).1, .inr ⟨t, uv, .inl rfl⟩⟩

/-- Lift a ball member along an arbitrary chain from c to u. No marks
are involved, and the threshold stays fixed even at intermediate levels. -/
theorem Ancestor.lift_ball (a : Ancestor i c j u) (nodes : NodeLaws M)
    (supply : ChildSupply M) (h : j < k) (ht : Threshold k t) (ball : NodeBall i c t x) :
    ∃ v, Ancestor i x j v ∧ NodeBall j u t v := by
  induction a with
  | refl => exact ⟨x, .refl ball.1, ball⟩
  | step _ p ih =>
    obtain ⟨y, b, hy⟩ := ih (Nat.lt_of_succ_lt h)
    obtain ⟨v, q, hv⟩ := supply.step nodes h ht p hy
    exact ⟨v, b.step q, hv⟩

theorem Projected.le (a : Projected i m x) : i ≤ m := by
  obtain ⟨_, _, b⟩ := a
  exact b.le

theorem Projected.node (a : Projected i m x) : Node i x := by
  obtain ⟨_, _, b⟩ := a
  exact b.node

/-- The inclusion from the parent inequality needs no extension hypothesis. -/
theorem Projected.mem_ball (a : Projected i m x) (center : Projected i m c)
    (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M) :
    NodeBall i c (ord.value (m+1)) x := by
  refine ⟨a.node, ?_⟩
  by_cases e : c = x
  · exact .inl e
  obtain ⟨s, sim⟩ := (nodes.similarity i c x center.node a.node e).exists
  have hs := (nodes.similarity_typed _ _ _ _ sim).2.2.2
  have bound := center.similarity_ge a ord nodes marks sim
  refine .inr ⟨s, sim, ?_⟩
  rcases ord.linear _ _ (ord.value_mem (m+1)) hs with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exact (bound gt).elim

/-- Every point in the ball lifts to a marked descendant. The only use
of the marking in this lift is the ball law at the final level. -/
theorem Projected.of_mem_ball (center : Projected i m c) (ord : OrderLaws M)
    (nodes : NodeLaws M) (marks : MarkLaws M) (supply : ChildSupply M)
    (ball : NodeBall i c (ord.value (m+1)) x) : Projected i m x := by
  obtain ⟨u, hu, a⟩ := center
  obtain ⟨v, b, hv⟩ := a.lift_ball nodes supply (Nat.lt_succ_self m)
    (ord.threshold_value (m+1)) ball
  exact ⟨v, (marks.ball_iff ord hu v).mpr hv, b⟩

/-- The full ball about any fixed projected center, including when i = m. -/
theorem Projected.ball_iff (center : Projected i m c) (ord : OrderLaws M)
    (nodes : NodeLaws M) (marks : MarkLaws M) (supply : ChildSupply M) (x : M) :
    Projected i m x ↔ NodeBall i c (ord.value (m+1)) x :=
  ⟨fun a => a.mem_ball center ord nodes marks, center.of_mem_ball ord nodes marks supply⟩

/-- The marked endpoint may be fixed in advance, independently of x. -/
theorem projected_iff_of_marked (ord : OrderLaws M) (nodes : NodeLaws M)
    (marks : MarkLaws M) (supply : ChildSupply M) (h : i ≤ m) (hu : Marked m u) :
    Projected i m x ↔ ∃ c, Ancestor i c m u ∧ NodeBall i c (ord.value (m+1)) x := by
  constructor
  · intro a
    obtain ⟨c, b⟩ := (nodes.existsUnique_ancestor h (marks.typed _ _ hu)).exists
    exact ⟨c, b, a.mem_ball ⟨u, hu, b⟩ ord nodes marks⟩
  · rintro ⟨c, b, ball⟩
    have center : Projected i m c := ⟨u, hu, b⟩
    exact center.of_mem_ball ord nodes marks supply ball

/-- Membership stated directly in terms of an ancestor of a marked node. -/
theorem projected_iff_exists_ball (ord : OrderLaws M) (nodes : NodeLaws M)
    (marks : MarkLaws M) (supply : ChildSupply M) :
    Projected i m x ↔ Node i x ∧ ∃ c u, Marked m u ∧ Ancestor i c m u ∧
      (c = x ∨ ∃ s, Similarity i c x s ∧ (ord.value (m+1) = s ∨ Below (ord.value (m+1)) s)) := by
  constructor
  · intro a
    obtain ⟨u, hu⟩ := marks.nonempty m
    obtain ⟨c, hc, hx, close⟩ := (projected_iff_of_marked ord nodes marks supply a.le hu).mp a
    exact ⟨hx, c, u, hu, hc, close⟩
  · rintro ⟨hx, c, u, hu, a, close⟩
    exact (projected_iff_of_marked ord nodes marks supply a.le hu).mpr ⟨c, a, hx, close⟩

/-- Every projection to an earlier level is a nonempty full ball. -/
theorem projected_eq_ball (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
    (supply : ChildSupply M) (h : i ≤ m) :
    ∃ c : M, Projected i m c ∧ {x | Projected i m x} = {x | NodeBall i c (ord.value (m+1)) x} := by
  obtain ⟨c, center⟩ := projected_nonempty nodes marks h
  exact ⟨c, center, Set.ext (center.ball_iff ord nodes marks supply)⟩

/-- Intersecting the projected balls about a near node gives the precise
test for nearness even when the thresholds have upper bounds. -/
theorem Near.ball_iff (center : Near i c) (ord : OrderLaws M)
    (nodes : NodeLaws M) (marks : MarkLaws M) (supply : ChildSupply M) (x : M) :
    Near i x ↔ Node i x ∧ (c = x ∨ ∃ s, Similarity i c x s ∧ ∀ k, Below (ord.value k) s) := by
  constructor
  · intro a
    refine ⟨a.node, ?_⟩
    by_cases e : c = x
    · exact .inl e
    obtain ⟨s, sim⟩ := (nodes.similarity i c x center.node a.node e).exists
    exact .inr ⟨s, sim, center.similarity_upper a ord nodes marks sim⟩
  · rintro ⟨hx, rfl | ⟨s, sim, high⟩⟩
    · exact center
    intro m h
    exact (center m h).of_mem_ball ord nodes marks supply ⟨hx, .inr ⟨s, sim, .inr (high _)⟩⟩

namespace ChildClause

open NodeClause (parent sim parent_qf ternary_qf realize_ternary)
open OrderClause (unary eq lt unary_qf eq_qf lt_qf)

/-- Five parameters c, x, u, s, t and one new child v. -/
def matrix (n k : ℕ) : lang.BoundedFormula Empty 6 :=
  (parent n 2 0 ⊓ (sim n 0 1 3 ⊓ (unary (thresholdSymbol k) 4 ⊓ (eq 4 3 ⊔ lt 4 3)))) ⟹
    (parent n 5 1 ⊓ sim (n+1) 2 5 4)

def sentence (n k : ℕ) : lang.Sentence := ∀' ∀' ∀' ∀' ∀' ∃' matrix n k

theorem matrix_qf (n k : ℕ) : (matrix n k).IsQF :=
  ((parent_qf ..).inf ((ternary_qf ..).inf ((unary_qf ..).inf
    ((eq_qf ..).sup (lt_qf ..))))).imp ((parent_qf ..).inf (ternary_qf ..))

theorem realize_iff (M : Type*) [lang.Structure M] (n k : ℕ) :
    M ⊨ sentence n k ↔ Holds M n k := by
  simp only [sentence, matrix, Holds, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, parent, sim, realize_ternary,
    unary, lt, eq, BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
  constructor
  · intro h c x u s t p sim ht le
    obtain ⟨v, hv⟩ := h c x u s t
    exact ⟨v, hv ⟨p, sim, ht, le⟩⟩
  · intro h c x u s t
    by_cases ready : Parent n u c ∧ Similarity n c x s ∧ Threshold k t ∧ (t = s ∨ Below t s)
    · obtain ⟨v, hv⟩ := h c x u s t ready.1 ready.2.1 ready.2.2.1 ready.2.2.2
      exact ⟨v, fun _ => hv⟩
    · exact ⟨c, fun e => (ready e).elim⟩

end ChildClause

/-- Only thresholds strictly above the parent level are requested. -/
def childSupplyTheory : lang.Theory :=
  {σ | ∃ n k : ℕ, n+1 < k ∧ σ = ChildClause.sentence n k}

theorem childSupplyTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ childSupplyTheory) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨n, k, _, rfl⟩ := h
  exact ⟨5, _, (ChildClause.matrix_qf n k).isExistential.ex, rfl⟩

theorem model_childSupply_iff (M : Type*) [lang.Structure M] :
    M ⊨ childSupplyTheory ↔ ChildSupply M := by
  rw [Theory.model_iff]
  constructor
  · intro h n k lt
    exact (ChildClause.realize_iff M n k).mp (h _ ⟨n, k, lt, rfl⟩)
  · rintro h _ ⟨n, k, lt, rfl⟩
    exact (ChildClause.realize_iff M n k).mpr (h n k lt)

theorem model_projected_ball_iff (ho : M ⊨ orderTheory) (hn : M ⊨ nodeTheory)
    (hm : M ⊨ markTheory) (hc : M ⊨ childSupplyTheory) (center : Projected i m c) (x : M) :
    Projected i m x ↔ NodeBall i c (((model_order_iff M).mp ho).value (m+1)) x :=
  center.ball_iff ((model_order_iff M).mp ho) ((model_node_iff M).mp hn)
    ((model_mark_iff M).mp hm) ((model_childSupply_iff M).mp hc) x

end VCSimpler.FO.Auxiliary
