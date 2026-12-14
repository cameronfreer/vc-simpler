module

public import VCSimpler.FO.AuxiliaryMarks
public import VCSimpler.FO.AuxiliaryNodes

/-! # Near nodes and the path through the marks

Level i denotes mathematical level i + 1. Projecting the marked ball from
level m gives nodes with pairwise similarity at least the threshold tₘ₊₁.
This bound alone suffices for uniqueness under cofinality.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {M : Type*} [lang.Structure M]

/-- A chain of parents, including the chain of length zero at a node. -/
inductive Ancestor (i : ℕ) (x : M) : ℕ → M → Prop
  | refl (hx : Node i x) : Ancestor i x i x
  | step {m : ℕ} {y z : M} (a : Ancestor i x m y) (p : Parent m z y) :
      Ancestor i x (m+1) z

/-- The projection of the marked ball at level m to level i. -/
def Projected (i m : ℕ) (x : M) : Prop :=
  ∃ y, Marked m y ∧ Ancestor i x m y

/-- A near node must project from every later mark, including the mark
at its own level. The witnesses may depend on the chosen level. -/
def Near (i : ℕ) (x : M) : Prop := ∀ m, i ≤ m → Projected i m x

def NearLevel (M : Type*) [lang.Structure M] (i : ℕ) : Prop := ∃ x : M, Near i x

structure MarkedPath (p : ℕ → M) : Prop where
  marked : ∀ i, Marked i (p i)
  parent : ∀ i, Parent i (p (i+1)) (p i)

variable {i j m : ℕ} {x y z : M}

namespace Ancestor

theorem node (a : Ancestor i x m y) : Node i x := by
  induction a with
  | refl hx => exact hx
  | step _ _ ih => exact ih

theorem le (a : Ancestor i x m y) : i ≤ m := by
  induction a with
  | refl => exact le_rfl
  | step _ _ ih => exact Nat.le_succ_of_le ih

theorem eq (a : Ancestor i x i y) : x = y := by
  cases a with
  | refl => rfl
  | step b _ => exact (Nat.not_succ_le_self _ b.le).elim

theorem unstep (a : Ancestor i x (m+1) z) (h : i ≤ m) :
    ∃ y, Ancestor i x m y ∧ Parent m z y := by
  cases a with
  | refl => exact (Nat.not_succ_le_self _ h).elim
  | step b p => exact ⟨_, b, p⟩

theorem trans (a : Ancestor i x j y) (b : Ancestor j y m z) : Ancestor i x m z := by
  induction b with
  | refl => exact a
  | step _ p ih => exact ih.step p

theorem marked (a : Ancestor i x m y) (marks : MarkLaws M) (hy : Marked m y) :
    Marked i x := by
  induction a with
  | refl => exact hy
  | step _ p ih => exact ih (marks.parent _ _ _ hy p)

end Ancestor

/-- Repeated parents project every node uniquely to each earlier level. -/
theorem NodeLaws.existsUnique_ancestor (nodes : NodeLaws M) (h : i ≤ m) (hy : Node m y) :
    ∃! x, Ancestor i x m y := by
  induction m, h using Nat.le_induction generalizing y with
  | base => exact ⟨y, .refl hy, fun _ a => a.eq⟩
  | succ m h ih =>
    obtain ⟨p, hp, uniq⟩ := nodes.parent m y hy
    obtain ⟨x, a, only⟩ := ih (nodes.parent_typed _ _ _ hp).2
    refine ⟨x, a.step hp, fun z b => ?_⟩
    obtain ⟨q, c, hq⟩ := b.unstep h
    exact only z (uniq q hq ▸ c)

theorem projected_nonempty (nodes : NodeLaws M) (marks : MarkLaws M) (h : i ≤ m) :
    ∃ x : M, Projected i m x := by
  obtain ⟨y, hy⟩ := marks.nonempty m
  obtain ⟨x, a⟩ := (nodes.existsUnique_ancestor h (marks.typed _ _ hy)).exists
  exact ⟨x, y, hy, a⟩

/-- Projections to a fixed level decrease as the marked level increases. -/
theorem Projected.mono (a : Projected i m x) (marks : MarkLaws M)
    (hij : i ≤ j) (hjm : j ≤ m) : Projected i j x := by
  induction m, hjm using Nat.le_induction with
  | base => exact a
  | succ m h ih =>
    obtain ⟨z, hz, b⟩ := a
    obtain ⟨y, c, p⟩ := b.unstep (hij.trans h)
    exact ih ⟨y, marks.parent _ _ _ hz p, c⟩

theorem Near.node (a : Near i x) : Node i x := by
  obtain ⟨_, _, b⟩ := a i le_rfl
  exact b.node

theorem Near.marked (a : Near i x) (marks : MarkLaws M) : Marked i x := by
  obtain ⟨y, hy, b⟩ := a i le_rfl
  exact b.marked marks hy

theorem Near.ancestor (a : Near j y) (marks : MarkLaws M) (b : Ancestor i x j y) :
    Near i x := by
  intro m h
  rcases le_total j m with le | le
  · obtain ⟨z, hz, c⟩ := a m le
    exact ⟨z, hz, b.trans c⟩
  · have proj : Projected i j x := ⟨y, a.marked marks, b⟩
    exact proj.mono marks h le

theorem Near.parent (a : Near (i+1) y) (nodes : NodeLaws M) (marks : MarkLaws M)
    (p : Parent i y x) : Near i x :=
  a.ancestor marks ((Ancestor.refl (nodes.parent_typed _ _ _ p).2).step p)

theorem nearLevels_initial (nodes : NodeLaws M) (marks : MarkLaws M)
    (h : i ≤ j) (near : NearLevel M j) : NearLevel M i := by
  obtain ⟨y, hy⟩ := near
  obtain ⟨x, b⟩ := (nodes.existsUnique_ancestor h hy.node).exists
  exact ⟨x, hy.ancestor marks b⟩

/-- If some level fails to be near, there is a first failure. The initial
segment can be empty, in which case the cutoff is zero. -/
theorem nearLevels_cases (nodes : NodeLaws M) (marks : MarkLaws M) :
    (∀ i, NearLevel M i) ∨ ∃ k, ∀ i, NearLevel M i ↔ i < k := by
  classical
  by_cases allNear : ∀ i, NearLevel M i
  · exact .inl allNear
  have miss := not_forall.mp allNear
  refine .inr ⟨Nat.find miss, fun i => ⟨fun hi => ?_, fun lt => ?_⟩⟩
  · exact lt_of_not_ge fun ge =>
      Nat.find_spec miss (nearLevels_initial nodes marks ge hi)
  · exact not_not.mp (Nat.find_min miss lt)

/-- Distinct ancestors force distinct descendants. Their similarity cannot
increase on the way down to the descendants. -/
theorem Ancestor.similarity_le {u v : M} (a : Ancestor i x m u) (b : Ancestor i y m v)
    (ord : OrderLaws M) (nodes : NodeLaws M) (s : Similarity i x y z) :
    ∃ w, Similarity m u v w ∧ ¬ Below z w := by
  induction a generalizing v with
  | refl =>
    rw [← b.eq]
    exact ⟨z, s, ord.irrefl z⟩
  | @step m p u a hp ih =>
    obtain ⟨q, c, hq⟩ := b.unstep a.le
    obtain ⟨t, st, bound⟩ := ih c
    obtain ⟨_, _, diff, ht⟩ := nodes.similarity_typed _ _ _ _ st
    have hu := (nodes.parent_typed _ _ _ hp).1
    have hv := (nodes.parent_typed _ _ _ hq).1
    have ne : u ≠ v := by
      rintro rfl
      exact diff ((nodes.parent _ _ hu).unique hp hq)
    obtain ⟨w, sw⟩ := (nodes.similarity _ _ _ hu hv ne).exists
    refine ⟨w, sw, fun lt => ?_⟩
    rcases ord.linear t w ht (nodes.similarity_typed _ _ _ _ sw).2.2.2 with e | tw | wt
    · exact bound (e.symm ▸ lt)
    · exact nodes.monotone _ _ _ _ _ _ _ hp hq sw st tw
    · exact bound (ord.trans _ _ _ lt wt)

/-- The projected ball still has the lower bound at the original level m. -/
theorem Projected.similarity_ge (a : Projected i m x) (b : Projected i m y)
    (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
    (s : Similarity i x y z) : ¬ Below z (ord.value (m+1)) := by
  obtain ⟨u, hu, ax⟩ := a
  obtain ⟨v, hv, ay⟩ := b
  obtain ⟨w, sw, bound⟩ := ax.similarity_le ay ord nodes s
  obtain ⟨nu, nv, diff, _⟩ := nodes.similarity_typed _ _ _ _ sw
  rcases ((marks.ball_iff ord hu v).mp hv).2 with e | ⟨t, st, low⟩
  · exact (diff e).elim
  · have eq : t = w := (nodes.similarity _ _ _ nu nv diff).unique st sw
    subst t
    intro lt
    exact bound (low.elim (fun e => e ▸ lt) (ord.trans _ _ _ lt))

/-- The similarity of two distinct near nodes is above every constant,
including the constants indexed below their own level. -/
theorem Near.similarity_upper (a : Near i x) (b : Near i y)
    (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
    (s : Similarity i x y z) (k : ℕ) : Below (ord.value k) z := by
  let m := max i k
  have h : i ≤ m := le_max_left _ _
  have bound := (a m h).similarity_ge (b m h) ord nodes marks s
  have lt := ord.value_lt (show k < m+1 from Nat.lt_succ_of_le (le_max_right _ _))
  have hz := (nodes.similarity_typed _ _ _ _ s).2.2.2
  rcases ord.linear _ _ (ord.value_mem (m+1)) hz with e | tz | zt
  · exact e ▸ lt
  · exact ord.trans _ _ _ lt tz
  · exact (bound zt).elim

/-- Cofinality in the order sort, allowing equality at a named threshold. -/
def OrderLaws.Cofinal (ord : OrderLaws M) : Prop :=
  ∀ x, InOrder x → ∃ k, ¬ Below (ord.value k) x

/-- In the manuscript this is the case where the set U of upper bounds is empty. -/
theorem OrderLaws.cofinal_iff_no_upper_bound (ord : OrderLaws M) :
    ord.Cofinal ↔ ¬ ∃ u, InOrder u ∧ ∀ k, ¬ Below u (ord.value k) := by
  constructor
  · rintro cofinal ⟨u, hu, upper⟩
    obtain ⟨k, hk⟩ := cofinal u hu
    have lt := ord.value_lt (Nat.lt_succ_self k)
    rcases ord.linear _ _ hu (ord.value_mem k) with e | lt' | gt
    · exact upper (k+1) (e.symm ▸ lt)
    · exact upper k lt'
    · exact hk gt
  · intro noUpper x hx
    by_contra bad
    refine noUpper ⟨x, hx, fun k lt => bad ⟨k, fun gt => ?_⟩⟩
    exact ord.irrefl x (ord.trans _ _ _ lt gt)

theorem Near.unique (a : Near i x) (b : Near i y) (ord : OrderLaws M)
    (nodes : NodeLaws M) (marks : MarkLaws M) (cofinal : ord.Cofinal) : x = y := by
  by_contra ne
  obtain ⟨z, s⟩ := (nodes.similarity _ _ _ a.node b.node ne).exists
  obtain ⟨k, hk⟩ := cofinal z (nodes.similarity_typed _ _ _ _ s).2.2.2
  exact hk (a.similarity_upper b ord nodes marks s k)

theorem NearLevel.existsUnique (h : NearLevel M i) (ord : OrderLaws M)
    (nodes : NodeLaws M) (marks : MarkLaws M) (cofinal : ord.Cofinal) :
    ∃! x : M, Near i x := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx, fun _ hy => hy.unique hx ord nodes marks cofinal⟩

variable {p : ℕ → M}

/-- A finite path, with no constraints on entries above m. -/
structure MarkedThrough (m : ℕ) (p : ℕ → M) : Prop where
  marked : ∀ i ≤ m, Marked i (p i)
  parent : ∀ i < m, Parent i (p (i+1)) (p i)

theorem MarkedThrough.ancestor (path : MarkedThrough m p) (marks : MarkLaws M)
    (h : i ≤ j) (hj : j ≤ m) : Ancestor i (p i) j (p j) := by
  induction j, h using Nat.le_induction with
  | base => exact .refl (marks.typed _ _ (path.marked i hj))
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).step (path.parent j hj)

/-- Projecting a marked node amounts to following a finite path through
the marks. All entries of the path through m are fixed by the last node. -/
theorem projected_iff_markedThrough (nodes : NodeLaws M) (marks : MarkLaws M) (h : i ≤ m) :
    Projected i m x ↔ ∃ p : ℕ → M, MarkedThrough m p ∧ p i = x := by
  constructor
  · rintro ⟨y, hy, a⟩
    have ny := marks.typed _ _ hy
    have chooseAncestor (j : ℕ) : ∃ z, j ≤ m → Ancestor j z m y := by
      by_cases le : j ≤ m
      · obtain ⟨z, b⟩ := (nodes.existsUnique_ancestor le ny).exists
        exact ⟨z, fun _ => b⟩
      · exact ⟨y, fun e => (le e).elim⟩
    choose p hp using chooseAncestor
    have marked (j) (hj : j ≤ m) := (hp j hj).marked marks hy
    refine ⟨p, ⟨marked, ?_⟩, (nodes.existsUnique_ancestor h ny).unique (hp i h) a⟩
    intro j hj
    obtain ⟨z, hz⟩ := (nodes.parent j _ (marks.typed _ _ (marked (j+1) hj))).exists
    have b := (Ancestor.refl (nodes.parent_typed _ _ _ hz).2).step hz
    have le := Nat.le_of_lt hj
    have e := (nodes.existsUnique_ancestor le ny).unique (b.trans (hp _ hj)) (hp j le)
    exact e ▸ hz
  · rintro ⟨p, path, rfl⟩
    exact ⟨p m, path.marked m le_rfl, path.ancestor marks h le_rfl⟩

theorem exists_markedThrough (nodes : NodeLaws M) (marks : MarkLaws M) (m : ℕ) :
    ∃ p : ℕ → M, MarkedThrough m p := by
  obtain ⟨x, a⟩ := projected_nonempty nodes marks (le_refl m)
  obtain ⟨p, path, _⟩ := (projected_iff_markedThrough nodes marks le_rfl).mp a
  exact ⟨p, path⟩

theorem Near.markedThrough (a : Near i x) (nodes : NodeLaws M) (marks : MarkLaws M)
    (h : i ≤ m) : ∃ p : ℕ → M, MarkedThrough m p ∧ p i = x :=
  (projected_iff_markedThrough nodes marks h).mp (a m h)

theorem MarkedPath.through (path : MarkedPath p) (m : ℕ) : MarkedThrough m p :=
  ⟨fun i _ => path.marked i, fun i _ => path.parent i⟩

theorem MarkedPath.ancestor (path : MarkedPath p) (marks : MarkLaws M) (h : i ≤ m) :
    Ancestor i (p i) m (p m) :=
  (path.through m).ancestor marks h le_rfl

theorem MarkedPath.near (path : MarkedPath p) (marks : MarkLaws M) (i : ℕ) :
    Near i (p i) :=
  fun m h => ⟨p m, path.marked m, path.ancestor marks h⟩

theorem MarkedPath.near_iff (path : MarkedPath p) (ord : OrderLaws M)
    (nodes : NodeLaws M) (marks : MarkLaws M) (cofinal : ord.Cofinal) :
    Near i x ↔ x = p i :=
  ⟨fun hx => hx.unique (path.near marks i) ord nodes marks cofinal,
    fun e => e.symm ▸ path.near marks i⟩

theorem MarkedPath.unique {q : ℕ → M} (hp : MarkedPath p) (hq : MarkedPath q)
    (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M) (cofinal : ord.Cofinal) :
    p = q :=
  funext fun i => (hq.near_iff ord nodes marks cofinal).mp (hp.near marks i)

/-- A choice of near nodes is automatically compatible. The actual parent
of each chosen node is near, so it must be the preceding choice. -/
theorem markedPath_iff_near (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
    (cofinal : ord.Cofinal) : MarkedPath p ↔ ∀ i, Near i (p i) := by
  refine ⟨fun path => path.near marks, fun h => ⟨fun i => (h i).marked marks, ?_⟩⟩
  intro i
  obtain ⟨q, hq⟩ := (nodes.parent i _ (h (i+1)).node).exists
  have eq := ((h (i+1)).parent nodes marks hq).unique (h i) ord nodes marks cofinal
  exact eq ▸ hq

theorem existsUnique_markedPath (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
    (cofinal : ord.Cofinal) (allNear : ∀ i, NearLevel M i) :
    ∃! p : ℕ → M, MarkedPath p := by
  choose p hp using (show ∀ i, ∃ x : M, Near i x from allNear)
  have path := (markedPath_iff_near ord nodes marks cofinal).mpr hp
  exact ⟨p, path, fun _ hq => hq.unique path ord nodes marks cofinal⟩

/-- The path criterion applied directly to models of the three S1 theories. -/
theorem model_markedPath_iff (ho : M ⊨ orderTheory) (hn : M ⊨ nodeTheory)
    (hm : M ⊨ markTheory) (cofinal : ((model_order_iff M).mp ho).Cofinal) :
    (∃! p : ℕ → M, MarkedPath p) ↔ ∀ i, NearLevel M i := by
  have marks := (model_mark_iff M).mp hm
  refine ⟨?_, existsUnique_markedPath ((model_order_iff M).mp ho)
    ((model_node_iff M).mp hn) marks cofinal⟩
  rintro ⟨p, path, _⟩ i
  exact ⟨p i, path.near marks i⟩

end VCSimpler.FO.Auxiliary
