module

public import VCSimpler.FO.AuxiliaryPaths
import Mathlib.Data.Set.Finite.Lattice

/-! # A local obstruction from the next marked ball

At Lean level n, similarity exactly t_(n+1) allows two nodes in the same
ball at this level. They cannot both be parents of marked children, since
the next ball uses t_(n+2). The branch construction uses no marks.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {M : Type*} [lang.Structure M] {n : ℕ} {x y : M}

theorem Projected.no_threshold_sibling (hx : Projected n (n+1) x)
    (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M) :
    ¬ ∃ y, Projected n (n+1) y ∧ Similarity n x y (ord.value (n+1)) := by
  rintro ⟨y, hy, s⟩
  exact hx.similarity_ge hy ord nodes marks s (ord.value_lt (Nat.lt_succ_self _))

theorem projected_succ_iff (nodes : NodeLaws M) :
    Projected n (n+1) x ↔ ∃ u, Marked (n+1) u ∧ Parent n u x := by
  constructor
  · rintro ⟨u, hu, a⟩
    obtain ⟨p, b, hp⟩ := a.unstep le_rfl
    exact ⟨u, hu, b.eq.symm ▸ hp⟩
  · rintro ⟨u, hu, hp⟩
    exact ⟨u, hu, (Ancestor.refl (nodes.parent_typed _ _ _ hp).2).step hp⟩

/-- The two existential requests over x cannot hold together, even without
cofinality. The second request names the threshold by its unary predicate. -/
theorem incompatible_marked_children (ord : OrderLaws M) (nodes : NodeLaws M)
    (marks : MarkLaws M) (n : ℕ) (x : M) :
    ¬ ((∃ u, Marked (n+1) u ∧ Parent n u x) ∧
      ∃ y v t, Marked (n+1) v ∧ Parent n v y ∧ Threshold (n+1) t ∧ Similarity n x y t) := by
  rintro ⟨first, y, v, t, hv, hp, ht, s⟩
  rw [(ord.threshold_iff _ _).mp ht] at s
  exact ((projected_succ_iff nodes).mpr first).no_threshold_sibling ord nodes marks
    ⟨y, (projected_succ_iff nodes).mpr ⟨v, hv, hp⟩, s⟩

theorem model_incompatible_marked_children (ho : M ⊨ orderTheory) (hn : M ⊨ nodeTheory)
    (hm : M ⊨ markTheory) (n : ℕ) (x : M) :
    ¬ ((∃ u, Marked (n+1) u ∧ Parent n u x) ∧
      ∃ y v t, Marked (n+1) v ∧ Parent n v y ∧ Threshold (n+1) t ∧ Similarity n x y t) :=
  incompatible_marked_children ((model_order_iff M).mp ho) ((model_node_iff M).mp hn)
    ((model_mark_iff M).mp hm) n x

/-- A branch in the reduct, independent of the interpretation of the marks. -/
structure Branch (p : ℕ → M) : Prop where
  node : ∀ i, Node i (p i)
  parent : ∀ i, Parent i (p (i+1)) (p i)

def HasChildren (M : Type*) [lang.Structure M] : Prop :=
  ∀ i (z : M), Node i z → ∃ u, Parent i u z

/-- The implicit root is shared by all nodes at Lean level zero. -/
def SameParent (n : ℕ) (x y : M) : Prop :=
  ∀ i, i+1 = n → ∀ z, Parent i x z → Parent i y z

theorem Branch.ancestor {p : ℕ → M} (b : Branch p) {i j : ℕ} (le : i ≤ j) :
    Ancestor i (p i) j (p j) := by
  induction j, le using Nat.le_induction with
  | base => exact .refl (b.node i)
  | succ j _ ih => exact ih.step (b.parent j)

theorem Ancestor.start_node {i m : ℕ} (b : Ancestor i x m y) : Node i x := by
  induction b with
  | refl h => exact h
  | step _ _ ih => exact ih

/-- Follow the unique ancestors down to x, then choose children recursively. -/
theorem NodeLaws.branch_through (nodes : NodeLaws M) (children : HasChildren M)
    (hx : Node n x) : ∃ p : ℕ → M, Branch p ∧ p n = x := by
  let D (i : ℕ) (z : M) := Node i z ∧ (i ≤ n → Ancestor i z n x)
  have initial : ∃ z, D 0 z := by
    obtain ⟨z, a⟩ := (nodes.existsUnique_ancestor (Nat.zero_le _) hx).exists
    exact ⟨z, a.start_node, fun _ => a⟩
  have step (i : ℕ) (z : M) (hz : D i z) : ∃ u, D (i+1) u ∧ Parent i u z := by
    by_cases le : i+1 ≤ n
    · obtain ⟨u, a⟩ := (nodes.existsUnique_ancestor le hx).exists
      have nu := a.start_node
      obtain ⟨v, hv⟩ := (nodes.parent i u nu).exists
      have b := (Ancestor.refl (nodes.parent_typed _ _ _ hv).2).step hv
      have lt := Nat.le_of_succ_le le
      have eq := (nodes.existsUnique_ancestor lt hx).unique (b.trans a) (hz.2 lt)
      exact ⟨u, ⟨nu, fun _ => a⟩, eq ▸ hv⟩
    · obtain ⟨u, hu⟩ := children i z hz.1
      exact ⟨u, ⟨(nodes.parent_typed _ _ _ hu).1, fun h => (le h).elim⟩, hu⟩
  let next (i : ℕ) (z : {z // D i z}) : {u // D (i+1) u} :=
    ⟨(step i z z.property).choose, (step i z z.property).choose_spec.1⟩
  let path : ∀ i, {z // D i z} := Nat.rec (motive := fun i => {z // D i z})
    ⟨initial.choose, initial.choose_spec⟩ next
  exact ⟨fun i => (path i).val, ⟨fun i => (path i).property.1,
    fun i => (step i (path i).val (path i).property).choose_spec.2⟩,
    ((path n).property.2 le_rfl).eq⟩

/-- Branches through siblings coincide before their split and never rejoin. -/
theorem Branch.split_iff {p q : ℕ → M} (bp : Branch p) (bq : Branch q)
    (nodes : NodeLaws M) (same : SameParent n (p n) (q n)) (ne : p n ≠ q n) (i : ℕ) :
    p i = q i ↔ i < n := by
  constructor
  · intro e
    by_contra! le
    have a : Ancestor n (p n) i (q i) := e ▸ bp.ancestor le
    exact ne ((nodes.existsUnique_ancestor le (bq.node i)).unique a (bq.ancestor le))
  · intro lt
    cases n with
    | zero => omega
    | succ m =>
      have eq := (nodes.parent m _ (bq.node (m+1))).unique
        (same m rfl _ (bp.parent m)) (bq.parent m)
      have le : i ≤ m := Nat.le_of_lt_succ lt
      have a : Ancestor i (p i) m (q m) := eq ▸ bp.ancestor le
      exact (nodes.existsUnique_ancestor le (bq.node m)).unique a (bq.ancestor le)

/-- Only a single sibling at the specified threshold is needed for this split. -/
theorem exists_sibling_branches (ord : OrderLaws M) (nodes : NodeLaws M)
    (children : HasChildren M)
    (sibling : ∃ y, Similarity n x y (ord.value (n+1)) ∧ SameParent n x y) :
    ∃ p q : ℕ → M, Branch p ∧ Branch q ∧ p n = x ∧
      Similarity n x (q n) (ord.value (n+1)) ∧ (∀ i, p i = q i ↔ i < n) := by
  obtain ⟨y, s, same⟩ := sibling
  obtain ⟨hx, hy, ne, _⟩ := nodes.similarity_typed _ _ _ _ s
  obtain ⟨p, bp, ep⟩ := nodes.branch_through children hx
  obtain ⟨q, bq, eq⟩ := nodes.branch_through children hy
  refine ⟨p, q, bp, bq, ep, by rwa [eq], ?_⟩
  exact bp.split_iff bq nodes (by rwa [ep, eq]) (by rwa [ep, eq])

/-- A local supply in the unmarked reduct. Only similarities at named
thresholds, not arbitrary order values, are required. -/
def SiblingSupply (ord : OrderLaws M) (n : ℕ) : Prop :=
  ∀ x : M, Node n x → ∀ k, ∃ y, Similarity n x y (ord.value k) ∧ SameParent n x y

/-- Moving the second node strictly closer to a third leaves its similarity
to the first unchanged. -/
theorem NodeLaws.similarity_of_closer (nodes : NodeLaws M) (ord : OrderLaws M)
    {z t u : M} (xy : Similarity n x y t) (yz : Similarity n y z u)
    (lt : Below t u) : Similarity n x z t := by
  obtain ⟨nx, ny, diff, ht⟩ := nodes.similarity_typed _ _ _ _ xy
  have nz := (nodes.similarity_typed _ _ _ _ yz).2.1
  have ne : x ≠ z := by
    rintro rfl
    have e := (nodes.similarity n x y nx ny diff).unique xy (nodes.symm _ _ _ _ yz)
    exact ord.irrefl u (e ▸ lt)
  obtain ⟨v, xz⟩ := (nodes.similarity n x z nx nz ne).exists
  rcases ord.linear t v ht (nodes.similarity_typed _ _ _ _ xz).2.2.2 with e | tv | vt
  · exact e.symm ▸ xz
  · exact (nodes.ultrametric _ _ _ _ _ _ _ xz (nodes.symm _ _ _ _ yz) xy ⟨tv, lt⟩).elim
  · exact (nodes.ultrametric _ _ _ _ _ _ _ xy yz xz ⟨vt, ord.trans _ _ _ vt lt⟩).elim

/-- Arbitrarily close siblings of one witness give infinitely many witnesses
at the original split threshold. -/
theorem SiblingSupply.avoid {ord : OrderLaws M} (supply : SiblingSupply ord n)
    (nodes : NodeLaws M) (hx : Node n x) {F : Set M} (fin : F.Finite) :
    ∃ z ∉ F, Similarity n x z (ord.value (n+1)) ∧ SameParent n x z := by
  obtain ⟨y, xy, same⟩ := supply x hx (n+1)
  have ny := (nodes.similarity_typed _ _ _ _ xy).2.1
  choose f sim par using fun k : ℕ => supply y ny (n+2+k)
  have inj : Function.Injective f := by
    intro i j e
    have s : Similarity n y (f i) (ord.value (n+2+j)) := e.symm ▸ sim j
    obtain ⟨_, hi, ne, _⟩ := nodes.similarity_typed _ _ _ _ (sim i)
    exact Nat.add_left_cancel (ord.value_injective ((nodes.similarity _ _ _ ny hi ne).unique
      (sim i) s))
  obtain ⟨_, ⟨k, rfl⟩, fresh⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finite fin
  exact ⟨f k, fresh, nodes.similarity_of_closer ord xy (sim k) (ord.value_lt (by omega)),
    fun i hi z p => par k i hi z (same i hi z p)⟩

private theorem finite_ancestors (nodes : NodeLaws M) (i : ℕ)
    {F : Set (ℕ × M)} (fin : F.Finite) :
    (⋃ f ∈ F, {u | Ancestor i u f.1 f.2}).Finite := by
  refine fin.biUnion fun f _ => Set.Subsingleton.finite ?_
  intro u hu v hv
  change Ancestor i u f.1 f.2 at hu
  have last {j : ℕ} {z : M} (a : Ancestor i u j z) : Node j z := by
    cases a with
    | refl h => exact h
    | step _ p => exact (nodes.parent_typed _ _ _ p).1
  exact (nodes.existsUnique_ancestor hu.le (last hu)).unique hu hv

/-- A branch constrained at x can avoid every listed cone based strictly
below x in the tree. First avoid all forbidden projections at the next level. -/
theorem NodeLaws.branch_avoiding (nodes : NodeLaws M) (children : HasChildren M)
    {ord : OrderLaws M} (supply : SiblingSupply ord (n+1)) (hx : Node n x)
    {F : Set (ℕ × M)} (fin : F.Finite) :
    ∃ p : ℕ → M, Branch p ∧ p n = x ∧ ∀ j > n, (j, p j) ∉ F := by
  obtain ⟨u, hu⟩ := children n x hx
  obtain ⟨v, fresh, sim, same⟩ := supply.avoid nodes (nodes.parent_typed _ _ _ hu).1
    (finite_ancestors nodes (n+1) fin)
  have nv := (nodes.similarity_typed _ _ _ _ sim).2.1
  obtain ⟨p, bp, e⟩ := nodes.branch_through children nv
  have ep : Parent n v (p n) := e ▸ bp.parent n
  refine ⟨p, bp, (nodes.parent n v nv).unique ep (same n rfl x hu), ?_⟩
  intro j hj bad
  apply fresh
  refine Set.mem_iUnion.mpr ⟨(j, p j), Set.mem_iUnion.mpr ⟨bad, ?_⟩⟩
  exact (show Ancestor (n+1) v j (p j) by rw [← e]; exact bp.ancestor hj)

/-- The sibling branch can avoid the finite list even at the split level.
The branch prescribed through x avoids it strictly after that level. -/
theorem exists_sibling_branches_avoiding (ord : OrderLaws M) (nodes : NodeLaws M)
    (children : HasChildren M) (siblings : SiblingSupply ord n)
    (later : SiblingSupply ord (n+1)) (hx : Node n x) {F : Set (ℕ × M)} (fin : F.Finite) :
    ∃ p q : ℕ → M, Branch p ∧ Branch q ∧ p n = x ∧
      Similarity n x (q n) (ord.value (n+1)) ∧ (∀ i, p i = q i ↔ i < n) ∧
      (∀ j > n, (j, p j) ∉ F) ∧ (∀ j ≥ n, (j, q j) ∉ F) := by
  obtain ⟨p, bp, ep, avoid⟩ := nodes.branch_avoiding children later hx fin
  obtain ⟨y, fresh, s, same⟩ := siblings.avoid nodes hx (finite_ancestors nodes n fin)
  obtain ⟨_, ny, ne, _⟩ := nodes.similarity_typed _ _ _ _ s
  obtain ⟨q, bq, eq⟩ := nodes.branch_through children ny
  refine ⟨p, q, bp, bq, ep, by rwa [eq],
    bp.split_iff bq nodes (by rwa [ep, eq]) (by rwa [ep, eq]), avoid, ?_⟩
  intro j hj bad
  apply fresh
  refine Set.mem_iUnion.mpr ⟨(j, q j), Set.mem_iUnion.mpr ⟨bad, ?_⟩⟩
  exact (show Ancestor n y j (q j) by rw [← eq]; exact bq.ancestor hj)

namespace Obstruction

open OrderClause (unary unary_qf)
open NodeClause (parent sim ternary parent_qf ternary_qf)

/-- Variable zero is the parameter x in both existential formulas. -/
def through (n : ℕ) : lang.BoundedFormula Empty 1 :=
  ∃' (unary (markSymbol (n+1)) 1 ⊓ parent n 1 0)

def beside (n : ℕ) : lang.BoundedFormula Empty 1 :=
  ∃' ∃' ∃' (unary (markSymbol (n+1)) 2 ⊓ (parent n 2 1 ⊓
    (unary (thresholdSymbol (n+1)) 3 ⊓ sim n 0 1 3)))

theorem through_existential (n : ℕ) : (through n).IsExistential :=
  ((unary_qf ..).inf (parent_qf ..)).isExistential.ex

theorem beside_existential (n : ℕ) : (beside n).IsExistential :=
  ((unary_qf ..).inf ((parent_qf ..).inf
    ((unary_qf ..).inf (ternary_qf ..)))).isExistential.ex.ex.ex

theorem realize_through (n : ℕ) (x : M) :
    (through n).Realize default ![x] ↔ ∃ u, Marked (n+1) u ∧ Parent n u x := by
  simp only [through, BoundedFormula.realize_ex, BoundedFormula.realize_inf, unary, parent,
    BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  exact Iff.rfl

theorem realize_beside (n : ℕ) (x : M) :
    (beside n).Realize default ![x] ↔
      ∃ y v t, Marked (n+1) v ∧ Parent n v y ∧ Threshold (n+1) t ∧ Similarity n x y t := by
  simp only [beside, BoundedFormula.realize_ex, BoundedFormula.realize_inf, unary, parent,
    sim, NodeClause.realize_ternary, BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂,
    Term.realize_var, Sum.elim_inr]
  exact Iff.rfl

theorem incompatible (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
    (n : ℕ) (x : M) :
    ¬ ((through n).Realize default ![x] ∧ (beside n).Realize default ![x]) := by
  rw [realize_through, realize_beside]
  exact incompatible_marked_children ord nodes marks n x

end Obstruction

end VCSimpler.FO.Auxiliary
