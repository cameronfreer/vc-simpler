module

public import VCSimpler.FO.AuxiliaryObstruction
import Mathlib.Data.Set.Finite.Lattice

/-! # Changing the marked balls above a fixed level

Avoiding a finite list of nodes is weaker than avoiding their balls. At the
first new level we choose a similarity in (t₀,t₁) missing the finitely many
values seen on the ancestors of the protected points. All higher balls then
avoid the protected points by the parent condition.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Remarking

open FirstOrder FirstOrder.Language

variable {M : Type*} [lang.Structure M] {ord : OrderLaws M}
  {n i j : ℕ} {x y z : M} {p : ℕ → M} {C : ℕ → M → Prop}

/-- The diagonal stands for infinite similarity. -/
def Close (ord : OrderLaws M) (i : ℕ) (x y : M) : Prop :=
  x = y ∨ ∃ t, Similarity i x y t ∧ (ord.value (i+1) = t ∨ Below (ord.value (i+1)) t)

/-- The semantic marking rules with the predicate supplied separately. -/
structure Valid (ord : OrderLaws M) (C : ℕ → M → Prop) : Prop where
  typed : ∀ i x, C i x → Node i x
  nonempty : ∀ i, ∃ x, C i x
  ball : ∀ i x y, C i x → (C i y ↔ Node i y ∧ Close ord i x y)
  parent : ∀ i x y, C (i+1) x → Parent i x y → C i y

theorem original (ord : OrderLaws M) (marks : MarkLaws M) : Valid ord Marked :=
  ⟨marks.typed, marks.nonempty, fun _ _ y h => marks.ball_iff ord h y, marks.parent⟩

/-- For the actual unary predicates the abstract laws are exactly S1's
marking rules, using the singleton interpretation of the thresholds. -/
theorem valid_iff (ord : OrderLaws M) : Valid ord Marked ↔ MarkLaws M := by
  refine ⟨fun h => ⟨h.typed, h.nonempty, ?_, h.parent⟩, original ord⟩
  intro i x y hx hy
  rw [h.ball i x y hx, and_iff_right hy]
  unfold Close
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨t, s, le⟩
    exact ⟨_, t, ord.threshold_value _, s, le⟩
  · rintro ⟨t, z, ht, s, le⟩
    rw [(ord.threshold_iff _ _).mp ht] at le
    exact ⟨z, s, le⟩

theorem Close.symm (h : Close ord i x y) (nodes : NodeLaws M) : Close ord i y x := by
  rcases h with rfl | ⟨t, s, le⟩
  · exact .inl rfl
  · exact .inr ⟨t, nodes.symm _ _ _ _ s, le⟩

private theorem below_of_le {a b c : M} (o : OrderLaws M)
    (lt : Below a b) (le : b = c ∨ Below b c) : Below a c :=
  le.elim (fun e => e ▸ lt) (o.trans _ _ _ lt)

theorem Close.trans (h : Close ord i x y) (k : Close ord i y z) (nodes : NodeLaws M) :
    Close ord i x z := by
  rcases h with rfl | ⟨u, xy, hu⟩
  · exact k
  rcases k with rfl | ⟨v, yz, hv⟩
  · exact .inr ⟨_, xy, hu⟩
  by_cases e : x = z
  · exact .inl e
  obtain ⟨w, xz⟩ := (nodes.similarity i x z (nodes.similarity_typed _ _ _ _ xy).1
    (nodes.similarity_typed _ _ _ _ yz).2.1 e).exists
  refine .inr ⟨w, xz, ?_⟩
  rcases ord.linear _ _ (ord.value_mem (i+1)) (nodes.similarity_typed _ _ _ _ xz).2.2.2
    with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exact (nodes.ultrametric _ _ _ _ _ _ _ xy yz xz
      ⟨below_of_le ord gt hu, below_of_le ord gt hv⟩).elim

/-- The parent similarity is strictly above the preceding threshold. -/
theorem Close.parent_strict {u v : M} (h : Close ord (i+1) u v)
    (nodes : NodeLaws M) (px : Parent i u x) (py : Parent i v y) :
    x = y ∨ ∃ t, Similarity i x y t ∧ Below (ord.value (i+1)) t := by
  rcases h with rfl | ⟨w, uv, hw⟩
  · exact .inl ((nodes.parent i _ (nodes.parent_typed _ _ _ px).1).unique px py)
  by_cases e : x = y
  · exact .inl e
  obtain ⟨t, xy⟩ := (nodes.similarity i x y (nodes.parent_typed _ _ _ px).2
    (nodes.parent_typed _ _ _ py).2 e).exists
  have lt := below_of_le ord (ord.value_lt (Nat.lt_succ_self (i+1))) hw
  have no := nodes.monotone _ _ _ _ _ _ _ px py uv xy
  refine .inr ⟨t, xy, ?_⟩
  rcases ord.linear _ _ (ord.value_mem (i+1)) (nodes.similarity_typed _ _ _ _ xy).2.2.2
    with eq | less | gt
  · exact (no (eq ▸ lt)).elim
  · exact less
  · exact (no (ord.trans _ _ _ gt lt)).elim

def Projects (C : ℕ → M → Prop) (n : ℕ) (x : M) : Prop :=
  ∃ u, C (n+1) u ∧ Parent n u x

theorem Valid.projected_strict (h : Valid ord C) (nodes : NodeLaws M)
    (hx : Projects C n x) (hy : Projects C n y) :
    x = y ∨ ∃ t, Similarity n x y t ∧ Below (ord.value (n+1)) t := by
  obtain ⟨u, hu, px⟩ := hx
  obtain ⟨v, hv, py⟩ := hy
  exact ((h.ball _ _ _ hu).mp hv).2.parent_strict nodes px py

theorem Valid.incompatible (h : Valid ord C) (nodes : NodeLaws M)
    (s : Similarity n x y (ord.value (n+1))) (hx : Projects C n x) :
    ¬ Projects C n y := by
  intro hy
  obtain ⟨nx, ny, ne, _⟩ := nodes.similarity_typed _ _ _ _ s
  rcases h.projected_strict nodes hx hy with e | ⟨t, st, lt⟩
  · exact ne e
  · rw [(nodes.similarity _ _ _ nx ny ne).unique st s] at lt
    exact ord.irrefl _ lt

def replaceAbove (ord : OrderLaws M) (n : ℕ) (p : ℕ → M) (i : ℕ) (x : M) : Prop :=
  if i ≤ n then Marked i x else Node i x ∧ Close ord i (p i) x

theorem replaceAbove_valid (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
    (b : Branch p) (old : Marked n (p n)) : Valid ord (replaceAbove ord n p) := by
  constructor
  · intro i x hx
    unfold replaceAbove at hx
    split at hx
    · exact marks.typed _ _ hx
    · exact hx.1
  · intro i
    by_cases le : i ≤ n
    · simpa only [replaceAbove, ite_eq_left le] using marks.nonempty i
    · exact ⟨p i, by rw [replaceAbove, ite_eq_right le]; exact ⟨b.node i, .inl rfl⟩⟩
  · intro i x y hx
    by_cases le : i ≤ n
    · rw [replaceAbove, ite_eq_left le] at hx ⊢
      exact marks.ball_iff ord hx y
    rw [replaceAbove, ite_eq_right le] at hx ⊢
    exact and_congr_right fun _ => ⟨fun h => (hx.2.symm nodes).trans h nodes,
      fun h => hx.2.trans h nodes⟩
  · intro i x y hx py
    by_cases le : i+1 ≤ n
    · rw [replaceAbove, ite_eq_left le] at hx
      rw [replaceAbove, ite_eq_left (Nat.le_of_succ_le le)]
      exact marks.parent _ _ _ hx py
    rw [replaceAbove, ite_eq_right le] at hx
    have close : Close ord i (p i) y :=
      (hx.2.parent_strict nodes (b.parent i) py).imp_right fun ⟨t, s, lt⟩ =>
        ⟨t, s, .inr lt⟩
    have hy := (nodes.parent_typed _ _ _ py).2
    unfold replaceAbove
    split
    · have e : i = n := by omega
      subst i
      exact ((original ord marks).ball _ _ _ old).mpr ⟨hy, close⟩
    · exact ⟨hy, close⟩

variable {F : Set M}

/-- At the first level being changed, request siblings at similarities
strictly between the first two thresholds. -/
def LowSiblings (ord : OrderLaws M) (i : ℕ) : Prop :=
  ∀ u : M, Node i u → ∀ t, Below (ord.value 0) t → Below t (ord.value 1) →
    ∃ v, Similarity i u v t ∧ SameParent i u v

private theorem fresh_value (o : OrderLaws M) (fin : F.Finite) {a b : M} (lt : Below a b) :
    ∃ t ∉ F, Below a t ∧ Below t b := by
  induction F, fin using Set.Finite.induction_on generalizing b with
  | empty =>
    obtain ⟨t, at', tb⟩ := o.dense _ _ lt
    exact ⟨t, Set.notMem_empty _, at', tb⟩
  | @insert u S _ _ ih =>
    obtain ⟨t, ht, at', tb⟩ := ih lt
    by_cases e : t = u
    · subst u
      obtain ⟨v, hv, av, vt⟩ := ih at'
      exact ⟨v, fun h => h.elim (fun eq => o.irrefl t (eq ▸ vt)) hv, av, o.trans _ _ _ vt tb⟩
    · exact ⟨t, fun h => h.elim e ht, at', tb⟩

private theorem end_node (nodes : NodeLaws M) (a : Ancestor i x j y) : Node j y := by
  cases a with
  | refl h => exact h
  | step _ p => exact (nodes.parent_typed _ _ _ p).1

/-- Each protected point determines at most one forbidden similarity from u,
because its level and its ancestor at i are unique. -/
private theorem finite_values (o : OrderLaws M) (nodes : NodeLaws M) (fin : F.Finite)
    (i : ℕ) (u : M) :
    (⋃ z ∈ F, {t | ∃ j v, Ancestor i v j z ∧ Similarity i u v t}).Finite := by
  refine fin.biUnion fun z _ => Set.Subsingleton.finite ?_
  rintro t ⟨j, v, a, s⟩ w ⟨k, r, b, h⟩
  have eq : j = k := by
    by_contra ne
    exact o.disjoint (.nodes j) (.nodes k) (by simpa) z (end_node nodes a) (end_node nodes b)
  subst k
  have e := (nodes.existsUnique_ancestor a.le (end_node nodes a)).unique a b
  subst r
  obtain ⟨nu, nv, diff, _⟩ := nodes.similarity_typed _ _ _ _ s
  exact (nodes.similarity _ _ _ nu nv diff).unique s h

/-- Choose a branch whose first new ball excludes all relevant ancestors,
even when the finite set contains points at many different levels. -/
theorem branch_avoiding_balls (nodes : NodeLaws M) (children : HasChildren M)
    (low : LowSiblings ord (n+1)) (hx : Node n x) (fin : F.Finite) :
    ∃ p : ℕ → M, Branch p ∧ p n = x ∧
      ∀ z ∈ F, ∀ j w, Ancestor (n+1) w j z → ¬ Close ord (n+1) (p (n+1)) w := by
  obtain ⟨u, hu⟩ := children n x hx
  obtain ⟨t, fresh, ht, lt⟩ := fresh_value ord (finite_values ord nodes fin (n+1) u)
    (ord.value_lt (Nat.zero_lt_succ 0))
  obtain ⟨v, uv, same⟩ := low u (nodes.parent_typed _ _ _ hu).1 t ht lt
  have nv := (nodes.similarity_typed _ _ _ _ uv).2.1
  obtain ⟨p, bp, e⟩ := nodes.branch_through children nv
  have pv : Parent n v (p n) := e ▸ bp.parent n
  refine ⟨p, bp, (nodes.parent n v nv).unique pv (same n rfl x hu), ?_⟩
  intro z hz j w anc close
  rw [e] at close
  apply fresh
  refine Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, j, w, anc, ?_⟩⟩
  rcases close with rfl | ⟨s, vw, ge⟩
  · exact uv
  · have before := ord.trans _ _ _ lt (ord.value_lt (show 1 < n+1+1 by omega))
    exact nodes.similarity_of_closer ord uv vw (below_of_le ord before ge)

theorem Valid.ancestor (h : Valid ord C) (a : Ancestor i x j y) (hy : C j y) : C i x := by
  induction a with
  | refl => exact hy
  | step _ p ih => exact ih (h.parent _ _ _ hy p)

/-- The entire chosen branch follows the new marks, including the unchanged
ancestors of its prescribed node. -/
theorem branch_marked (ord : OrderLaws M) (marks : MarkLaws M) (b : Branch p)
    (old : Marked n (p n)) (i : ℕ) : replaceAbove ord n p i (p i) := by
  unfold replaceAbove
  split
  · rename_i le
    exact (b.ancestor le).marked marks old
  · exact ⟨b.node i, .inl rfl⟩

/-- Agreement on the entire initial segment and all unary mark tests on F. -/
structure Preserves (n : ℕ) (F : Set M) (C : ℕ → M → Prop) : Prop where
  initial : ∀ i ≤ n, ∀ z, C i z ↔ Marked i z
  protectedPoints : ∀ z ∈ F, ∀ i, C i z ↔ Marked i z

theorem exists_remarking (nodes : NodeLaws M) (marks : MarkLaws M) (children : HasChildren M)
    (low : LowSiblings ord (n+1)) (hx : Marked n x) (fin : F.Finite)
    (clear : ∀ z ∈ F, ∀ j > n, ¬ Marked j z) :
    ∃ p : ℕ → M, Branch p ∧ p n = x ∧ Valid ord (replaceAbove ord n p) ∧
      Preserves n F (replaceAbove ord n p) ∧ Projects (replaceAbove ord n p) n x := by
  obtain ⟨p, bp, e, avoid⟩ := branch_avoiding_balls nodes children low (marks.typed _ _ hx) fin
  have valid := replaceAbove_valid ord nodes marks bp (show Marked n (p n) by rwa [e])
  have init (i) (hi : i ≤ n) (z : M) : replaceAbove ord n p i z ↔ Marked i z := by
    rw [replaceAbove, ite_eq_left hi]
  refine ⟨p, bp, e, valid, ⟨init, ?_⟩, p (n+1), ?_, by rw [← e]; exact bp.parent n⟩
  · intro z hz j
    by_cases le : j ≤ n
    · exact init j le z
    have lt := Nat.lt_of_not_ge le
    refine ⟨fun h => ?_, fun h => (clear z hz j lt h).elim⟩
    obtain ⟨w, a⟩ := (nodes.existsUnique_ancestor (show n+1 ≤ j from lt)
      (valid.typed _ _ h)).exists
    have hw := valid.ancestor a h
    rw [replaceAbove, ite_eq_right (Nat.not_succ_le_self _)] at hw
    exact (avoid z hz j w a hw.2).elim
  · exact branch_marked ord marks bp (by rwa [e]) _

/-- At a split of similarity exactly t_(n+1), the two projected balls
are disjoint, even if there are other possible centers of projection. -/
theorem disjoint_projections {D : ℕ → M → Prop} (nodes : NodeLaws M)
    (h : Valid ord C) (k : Valid ord D)
    (s : Similarity n x y (ord.value (n+1))) (hx : Projects C n x) (hy : Projects D n y) :
    Disjoint {z | Projects C n z} {z | Projects D n z} := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rcases k.projected_strict nodes hy hz' with e | ⟨t, yz, lt⟩
  · exact h.incompatible nodes s hx (e.symm ▸ (show Projects C n z from hz))
  · exact h.incompatible nodes (nodes.similarity_of_closer ord s yz lt) hx hz

/-- The two assignments give opposite answers to the existential requests
over x. Each is obtained by following an actual branch above n. -/
structure Split (ord : OrderLaws M) (n : ℕ) (x : M) (F : Set M)
    (C D : ℕ → M → Prop) : Prop where
  left : Valid ord C
  right : Valid ord D
  keepLeft : Preserves n F C
  keepRight : Preserves n F D
  through : Projects C n x
  beside : ∃ y, Projects D n y ∧ Similarity n x y (ord.value (n+1))
  disjoint : Disjoint {z | Projects C n z} {z | Projects D n z}

theorem Split.not_through {D : ℕ → M → Prop} (h : Split ord n x F C D) :
    ¬ Projects D n x := fun hx => Set.disjoint_left.mp h.disjoint h.through hx

theorem Split.not_beside {D : ℕ → M → Prop} (h : Split ord n x F C D) (nodes : NodeLaws M) :
    ¬ ∃ y, Projects C n y ∧ Similarity n x y (ord.value (n+1)) := by
  rintro ⟨y, hy, s⟩
  exact h.left.incompatible nodes s h.through hy

/-- Prescribed centers in the original ball. Membership of y follows
from the similarity at the split and membership of x. -/
theorem split_at (nodes : NodeLaws M) (marks : MarkLaws M) (children : HasChildren M)
    (low : LowSiblings ord (n+1)) (hx : Marked n x)
    (s : Similarity n x y (ord.value (n+1))) (fin : F.Finite)
    (clear : ∀ z ∈ F, ∀ j > n, ¬ Marked j z) :
    ∃ p q : ℕ → M, Branch p ∧ Branch q ∧ p n = x ∧ q n = y ∧
      Split ord n x F (replaceAbove ord n p) (replaceAbove ord n q) := by
  have hy := (marks.ball_iff ord hx y).mpr
    ⟨(nodes.similarity_typed _ _ _ _ s).2.1, .inr ⟨_, s, .inl rfl⟩⟩
  obtain ⟨p, bp, ep, vp, kp, px⟩ := exists_remarking nodes marks children low hx fin clear
  obtain ⟨q, bq, eq, vq, kq, qy⟩ := exists_remarking nodes marks children low hy fin clear
  exact ⟨p, q, bp, bq, ep, eq, vp, vq, kp, kq, px, ⟨y, qy, s⟩,
    disjoint_projections nodes vp vq s px qy⟩

/-- Choose a sibling as in the unmarked branch construction, keeping all
marks through n and every mark on F. No cofinality hypothesis is needed. -/
theorem exists_incompatible_remarkings (ord : OrderLaws M) (nodes : NodeLaws M)
    (marks : MarkLaws M) (children : HasChildren M) (siblings : SiblingSupply ord n)
    (low : LowSiblings ord (n+1)) (hx : Marked n x) (fin : F.Finite)
    (clear : ∀ z ∈ F, ∀ j > n, ¬ Marked j z) :
    ∃ p q : ℕ → M, Branch p ∧ Branch q ∧ p n = x ∧
      Similarity n x (q n) (ord.value (n+1)) ∧ (∀ i, p i = q i ↔ i < n) ∧
      Split ord n x F (replaceAbove ord n p) (replaceAbove ord n q) := by
  obtain ⟨y, s, same⟩ := siblings x (marks.typed _ _ hx) (n+1)
  obtain ⟨p, q, bp, bq, ep, eq, split⟩ := split_at nodes marks children low hx s fin clear
  have ne := (nodes.similarity_typed _ _ _ _ s).2.2.1
  exact ⟨p, q, bp, bq, ep, by rwa [eq],
    bp.split_iff bq nodes (by rwa [ep, eq]) (by rwa [ep, eq]), split⟩

end VCSimpler.FO.Auxiliary.Remarking
