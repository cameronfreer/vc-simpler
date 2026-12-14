module

public import VCSimpler.FO.AuxiliaryPaths
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Hom.Lex
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Tactic.DeriveFintype

/-! # The order with its named thresholds

The first constant strictly above a point determines its interval. We
match corresponding intervals by Cantor's theorem, separating off a
least element when present. The points with no such constant form the
only part whose order type can vary.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Set

/-- The three possibilities for the upper bounds of all the constants. -/
inductive TailCase
  | empty
  | least
  | noLeast
  deriving DecidableEq, Fintype

theorem TailCase.card : Fintype.card TailCase = 3 := by decide

namespace ThresholdIntervals

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Order isomorphisms on the fibers of two monotone maps glue to an
order isomorphism preserving the common index. -/
private theorem glue {ι : Type*} [LinearOrder ι] {f : α → ι} {g : β → ι}
    (hf : Monotone f) (hg : Monotone g)
    (pieces : ∀ i, Nonempty ({x // f x = i} ≃o {y // g y = i})) :
    ∃ e : α ≃o β, ∀ x, g (e x) = f x := by
  let e (i) := (pieces i).some
  let φ (x : α) : β := (e (f x) ⟨x, rfl⟩).val
  have index (x : α) : g (φ x) = f x := (e (f x) ⟨x, rfl⟩).property
  have onPiece {i} (x : α) (hx : f x = i) : φ x = (e i ⟨x, hx⟩).val := by
    subst i
    rfl
  have mono : StrictMono φ := by
    intro x y xy
    rcases (hf xy.le).lt_or_eq with lt | eq
    · exact lt_of_not_ge fun ge => lt.not_ge (by simpa only [index] using hg ge)
    · rw [onPiece y eq.symm]
      exact (e (f x)).strictMono
        (show (⟨x, rfl⟩ : {z // f z = f x}) < ⟨y, eq.symm⟩ from xy)
  have onto : Function.Surjective φ := by
    intro y
    obtain ⟨⟨x, hx⟩, he⟩ := (e (g y)).surjective ⟨y, rfl⟩
    exact ⟨x, (onPiece x hx).trans (congrArg Subtype.val he)⟩
  exact ⟨mono.orderIsoOfSurjective φ onto, index⟩

section

variable [Countable α] [Countable β] [DenselyOrdered α] [DenselyOrdered β]
    [NoMaxOrder α] [NoMaxOrder β]

/-- A least endpoint contributes a singleton followed by an open ray. -/
private theorem isoWithLeast (a : α) (b : β) (ha : ∀ x, a ≤ x) (hb : ∀ y, b ≤ y) :
    Nonempty (α ≃o β) := by
  let : Unique (Iic a) :=
    ⟨⟨⟨a, le_rfl⟩⟩, fun x => Subtype.ext (le_antisymm x.property (ha x))⟩
  let : Unique (Iic b) :=
    ⟨⟨⟨b, le_rfl⟩⟩, fun y => Subtype.ext (le_antisymm y.property (hb y))⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense (Ioi a) (Ioi b)
  exact ⟨(OrderIso.sumLexIicIoi a).symm.trans
    (((OrderIso.ofUnique (Iic a) (Iic b)).sumLexCongr e).trans (OrderIso.sumLexIicIoi b))⟩

private theorem isoOfCases (inh : Nonempty α ↔ Nonempty β)
    (least : (∃ a : α, ∀ x, ¬ x < a) ↔ ∃ b : β, ∀ y, ¬ y < b) :
    Nonempty (α ≃o β) := by
  by_cases h : Nonempty α
  · have h' := inh.mp h
    by_cases bot : ∃ a : α, ∀ x, ¬ x < a
    · obtain ⟨b, hb⟩ := least.mp bot
      obtain ⟨a, ha⟩ := bot
      exact isoWithLeast a b (fun x => le_of_not_gt (ha x)) (fun y => le_of_not_gt (hb y))
    · have bot' := mt least.mpr bot
      have : NoMinOrder α := ⟨fun x => by
        by_contra none
        exact bot ⟨x, fun y lt => none ⟨y, lt⟩⟩⟩
      have : NoMinOrder β := ⟨fun x => by
        by_contra none
        exact bot' ⟨x, fun y lt => none ⟨y, lt⟩⟩⟩
      exact Order.iso_of_countable_dense α β
  · have : IsEmpty α := ⟨fun x => h ⟨x⟩⟩
    have : IsEmpty β := ⟨fun y => h (inh.mpr ⟨y⟩)⟩
    exact ⟨OrderIso.ofIsEmpty α β⟩

end

open scoped Classical in
/-- Index by the first constant strictly above x. The top index is the
entire set of upper bounds. -/
private noncomputable def slot (t : ℕ → α) (x : α) : WithTop ℕ :=
  if h : ∃ n, x < t n then ↑(Nat.find h) else ⊤

variable {t : ℕ → α} {u : ℕ → β}

private theorem slot_le (ht : StrictMono t) (x : α) (n : ℕ) :
    slot t x ≤ ↑n ↔ x < t n := by
  unfold slot
  split
  · rename_i h
    erw [WithTop.coe_le_coe]
    exact ⟨fun le => lt_of_lt_of_le (Nat.find_spec h) (ht.monotone le), Nat.find_min' h⟩
  · rename_i h
    exact iff_of_false (not_le.mpr (WithTop.coe_lt_top n)) (fun lt => h ⟨n, lt⟩)

private theorem slot_mono (ht : StrictMono t) : Monotone (slot t) := by
  intro x y le
  cases eq : slot t y using WithTop.recTopCoe with
  | top => exact le_top
  | coe n => exact (slot_le ht x n).mpr (lt_of_le_of_lt le ((slot_le ht y n).mp eq.le))

private def piece (t : ℕ → α) (k : WithTop ℕ) : Set α := {x | slot t x = k}

private theorem initial (ht : StrictMono t) : piece t ↑(0 : ℕ) = Iio (t 0) := by
  ext x
  change slot t x = ↑(0 : ℕ) ↔ x < t 0
  rw [← slot_le ht]
  exact ⟨Eq.le, fun le => le_antisymm le bot_le⟩

private theorem interval (ht : StrictMono t) (n : ℕ) :
    piece t ↑(n+1) = Ico (t n) (t (n+1)) := by
  ext x
  have step : slot t x < ↑(n+1) ↔ slot t x ≤ ↑n := by
    cases slot t x using WithTop.recTopCoe with
    | top => simp
    | coe k =>
      erw [WithTop.coe_lt_coe, WithTop.coe_le_coe, Nat.lt_succ_iff]
      rfl
  change slot t x = ↑(n+1) ↔ t n ≤ x ∧ x < t (n+1)
  rw [le_antisymm_iff, ← not_lt (a := slot t x), step, slot_le ht, slot_le ht, not_lt]
  exact and_comm

private def tail (t : ℕ → α) : Set α := {x | ∀ n, ¬ x < t n}

private theorem last (t : ℕ → α) : piece t ⊤ = tail t := by
  ext x
  change slot t x = ⊤ ↔ ∀ n, ¬ x < t n
  unfold slot
  split
  · rename_i h
    exact iff_of_false WithTop.coe_ne_top (fun all => h.elim fun n lt => all n lt)
  · rename_i h
    exact iff_of_true rfl (fun n lt => h ⟨n, lt⟩)

private theorem tailConnected (t : ℕ → α) : OrdConnected (tail t) :=
  ⟨fun _ hx _ _ _ h n lt => hx n (lt_of_le_of_lt h.1 lt)⟩

private theorem tailNoMax [NoMaxOrder α] (t : ℕ → α) : NoMaxOrder (tail t) := by
  constructor
  intro x
  obtain ⟨y, xy⟩ := exists_gt x.val
  exact ⟨⟨y, fun n lt => x.property n (xy.trans lt)⟩, xy⟩

variable [Countable α] [Countable β] [DenselyOrdered α] [DenselyOrdered β]
    [NoMaxOrder α] [NoMaxOrder β]
variable [NoMinOrder α] [NoMinOrder β]

private theorem matchPieces (ht : StrictMono t) (hu : StrictMono u)
    (inh : Nonempty (tail t) ↔ Nonempty (tail u))
    (least : (∃ a : tail t, ∀ x, ¬ x < a) ↔ ∃ b : tail u, ∀ y, ¬ y < b)
    (k : WithTop ℕ) : Nonempty (piece t k ≃o piece u k) := by
  cases k using WithTop.recTopCoe with
  | top =>
    rw [last, last]
    have := tailConnected t
    have := tailConnected u
    have := tailNoMax t
    have := tailNoMax u
    exact isoOfCases inh least
  | coe n =>
    cases n with
    | zero =>
      erw [initial ht, initial hu]
      exact Order.iso_of_countable_dense _ _
    | succ n =>
      erw [interval ht n, interval hu n]
      exact isoWithLeast ⟨t n, le_rfl, ht (Nat.lt_succ_self n)⟩
        ⟨u n, le_rfl, hu (Nat.lt_succ_self n)⟩ (fun x => x.property.1) (fun y => y.property.1)

private theorem matchConstants (ht : StrictMono t) (hu : StrictMono u)
    (inh : Nonempty (tail t) ↔ Nonempty (tail u))
    (least : (∃ a : tail t, ∀ x, ¬ x < a) ↔ ∃ b : tail u, ∀ y, ¬ y < b) :
    ∃ e : α ≃o β, ∀ n, e (t n) = u n := by
  obtain ⟨e, index⟩ := glue (slot_mono ht) (slot_mono hu) (matchPieces ht hu inh least)
  have cuts (x : α) (n : ℕ) : e x < u n ↔ x < t n := by
    rw [← slot_le hu, index, slot_le ht]
  refine ⟨e, fun n => le_antisymm ?_ ?_⟩
  · apply le_of_not_gt
    intro lt
    have bad := (cuts (e.symm (u n)) n).mpr (e.symm_apply_lt.mpr lt)
    simp at bad
  · exact le_of_not_gt fun lt => lt_irrefl _ ((cuts (t n) n).mp lt)

end ThresholdIntervals

/-- Only the order sort participates in the isomorphism. -/
abbrev OrderPoint (M : Type*) [lang.Structure M] := {x : M // InOrder x}

variable {M N : Type*} [lang.Structure M] [lang.Structure N]

namespace OrderLaws

variable (o : OrderLaws M)

noncomputable def point (k : ℕ) : OrderPoint M := ⟨o.value k, o.value_mem k⟩

/-- Membership in U, the set of upper bounds of the named thresholds. -/
def Upper (x : M) : Prop := InOrder x ∧ ∀ k, ¬ Below x (o.value k)

def HasLeastUpper : Prop := ∃ a, o.Upper a ∧ ∀ x, o.Upper x → ¬ Below x a

open scoped Classical in
noncomputable def tailCase : TailCase :=
  if o.Cofinal then .empty else if o.HasLeastUpper then .least else .noLeast

theorem tailCase_empty_iff : o.tailCase = .empty ↔ o.Cofinal := by
  unfold tailCase
  split_ifs <;> simp_all

theorem tailCase_least_iff : o.tailCase = .least ↔ o.HasLeastUpper := by
  have ne : o.HasLeastUpper → ¬ o.Cofinal := by
    rintro ⟨x, hx, _⟩ cofinal
    exact o.cofinal_iff_no_upper_bound.mp cofinal ⟨x, hx⟩
  unfold tailCase
  split_ifs <;> simp_all

theorem tailCase_noLeast_iff : o.tailCase = .noLeast ↔
    (∃ x, o.Upper x) ∧ ¬ o.HasLeastUpper := by
  have eq : o.Cofinal ↔ ¬ ∃ x, o.Upper x := o.cofinal_iff_no_upper_bound
  unfold tailCase
  split_ifs <;> simp_all

/-- Install the semantic order locally, avoiding any order instance on
the ambient model or any dependence on an order it already carries. -/
private noncomputable abbrev asLinearOrder : LinearOrder (OrderPoint M) := by
  let r (x y : OrderPoint M) := Below x.val y.val
  have sto : IsStrictTotalOrder (OrderPoint M) r := {
    irrefl := fun x => o.irrefl x
    trans := fun x y z => o.trans x y z
    trichotomous := fun x y h k => Subtype.ext
      ((o.linear _ _ x.property y.property).resolve_right (fun e => e.elim h k)) }
  exact @linearOrderOfSTO (OrderPoint M) r sto (Classical.decRel _)

private theorem orderProperties :
    letI := o.asLinearOrder
    DenselyOrdered (OrderPoint M) ∧ NoMinOrder (OrderPoint M) ∧
      NoMaxOrder (OrderPoint M) ∧ StrictMono o.point := by
  let := o.asLinearOrder
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, fun _ _ lt => o.value_lt lt⟩
  · intro x y lt
    obtain ⟨z, xz, zy⟩ := o.dense x y lt
    exact ⟨⟨z, (o.typed _ _ xz).2⟩, xz, zy⟩
  · intro x
    obtain ⟨y, lt⟩ := o.noMin x x.property
    exact ⟨⟨y, (o.typed _ _ lt).1⟩, lt⟩
  · intro x
    obtain ⟨y, lt⟩ := o.noMax x x.property
    exact ⟨⟨y, (o.typed _ _ lt).2⟩, lt⟩

open ThresholdIntervals

private theorem tailInhabited :
    letI := o.asLinearOrder
    Nonempty (tail o.point) ↔ ¬ o.Cofinal := by
  rw [o.cofinal_iff_no_upper_bound, not_not]
  constructor
  · rintro ⟨⟨⟨x, hx⟩, hi⟩⟩
    exact ⟨x, hx, hi⟩
  · rintro ⟨x, hx, hi⟩
    exact ⟨⟨⟨x, hx⟩, hi⟩⟩

private theorem tailLeast :
    letI := o.asLinearOrder
    (∃ a : tail o.point, ∀ x, ¬ x < a) ↔ o.HasLeastUpper := by
  constructor
  · rintro ⟨⟨⟨x, hx⟩, hi⟩, least⟩
    exact ⟨x, ⟨hx, hi⟩, fun y hy => least ⟨⟨y, hy.1⟩, hy.2⟩⟩
  · rintro ⟨x, hx, least⟩
    exact ⟨⟨⟨x, hx.1⟩, hx.2⟩, fun y => least y.val ⟨y.val.property, y.property⟩⟩

end OrderLaws

/-- A bijection of the order sorts preserving the strict order and every
named constant, including the initial threshold. -/
structure ThresholdIso (o : OrderLaws M) (p : OrderLaws N) where
  toEquiv : OrderPoint M ≃ OrderPoint N
  below_iff : ∀ x y, Below (toEquiv x).val (toEquiv y).val ↔ Below x.val y.val
  map_point : ∀ k, toEquiv (o.point k) = p.point k

namespace ThresholdIso

variable {o : OrderLaws M} {p : OrderLaws N} (e : ThresholdIso o p)

def symm : ThresholdIso p o where
  toEquiv := e.toEquiv.symm
  below_iff x y := by
    simpa only [Equiv.apply_symm_apply] using
      (e.below_iff (e.toEquiv.symm x) (e.toEquiv.symm y)).symm
  map_point k := e.toEquiv.symm_apply_eq.mpr (e.map_point k).symm

theorem threshold_iff (k : ℕ) (x : OrderPoint M) :
    Threshold k (e.toEquiv x).val ↔ Threshold k x.val := by
  rw [p.threshold_iff, o.threshold_iff]
  change (e.toEquiv x).val = (p.point k).val ↔ x.val = (o.point k).val
  rw [← e.map_point, Subtype.ext_iff.symm, Subtype.ext_iff.symm, e.toEquiv.injective.eq_iff]

theorem upper_iff (x : OrderPoint M) : p.Upper (e.toEquiv x).val ↔ o.Upper x.val := by
  have cuts (k : ℕ) : Below (e.toEquiv x).val (p.value k) ↔ Below x.val (o.value k) := by
    have eq := e.below_iff x (o.point k)
    rw [e.map_point] at eq
    exact eq
  exact ⟨fun h => ⟨x.property, fun k lt => h.2 k ((cuts k).mpr lt)⟩,
    fun h => ⟨(e.toEquiv x).property, fun k lt => h.2 k ((cuts k).mp lt)⟩⟩

include e

theorem cofinal_iff : o.Cofinal ↔ p.Cofinal := by
  rw [o.cofinal_iff_no_upper_bound, p.cofinal_iff_no_upper_bound]
  apply not_congr
  constructor
  · rintro ⟨x, hx, high⟩
    exact ⟨_, (e.upper_iff ⟨x, hx⟩).mpr ⟨hx, high⟩⟩
  · rintro ⟨x, hx, high⟩
    exact ⟨_, (e.symm.upper_iff ⟨x, hx⟩).mpr ⟨hx, high⟩⟩

private theorem map_least (h : o.HasLeastUpper) : p.HasLeastUpper := by
  obtain ⟨a, ha, low⟩ := h
  let x : OrderPoint M := ⟨a, ha.1⟩
  refine ⟨_, (e.upper_iff x).mpr ha, ?_⟩
  intro y hy lt
  obtain ⟨z, eq⟩ := e.toEquiv.surjective ⟨y, hy.1⟩
  have hz : p.Upper (e.toEquiv z).val := by rw [eq]; exact hy
  apply low z.val ((e.upper_iff z).mp hz)
  apply (e.below_iff z x).mp
  rw [eq]
  exact lt

theorem hasLeastUpper_iff : o.HasLeastUpper ↔ p.HasLeastUpper :=
  ⟨e.map_least, e.symm.map_least⟩

theorem tailCase_eq : o.tailCase = p.tailCase := by
  unfold OrderLaws.tailCase
  by_cases hc : o.Cofinal
  · rw [ite_eq_left hc, ite_eq_left (e.cofinal_iff.mp hc)]
  rw [ite_eq_right hc, ite_eq_right (mt e.cofinal_iff.mpr hc)]
  by_cases hl : o.HasLeastUpper
  · rw [ite_eq_left hl, ite_eq_left (e.hasLeastUpper_iff.mp hl)]
  · rw [ite_eq_right hl, ite_eq_right (mt e.hasLeastUpper_iff.mpr hl)]

end ThresholdIso

section

variable [Countable (OrderPoint M)] [Countable (OrderPoint N)]

/-- Cantor's theorem on the successive intervals gives an isomorphism
fixing the enumeration of thresholds. Only the two order sorts need
to be countable. -/
theorem OrderLaws.exists_thresholdIso (o : OrderLaws M) (p : OrderLaws N)
    (same : o.tailCase = p.tailCase) : Nonempty (ThresholdIso o p) := by
  let := o.asLinearOrder
  let := p.asLinearOrder
  obtain ⟨da, mina, maxa, ha⟩ := o.orderProperties
  obtain ⟨db, minb, maxb, hb⟩ := p.orderProperties
  have cofinal : o.Cofinal ↔ p.Cofinal := by
    rw [← o.tailCase_empty_iff, ← p.tailCase_empty_iff, same]
  have least : o.HasLeastUpper ↔ p.HasLeastUpper := by
    rw [← o.tailCase_least_iff, ← p.tailCase_least_iff, same]
  obtain ⟨e, point⟩ := ThresholdIntervals.matchConstants ha hb
    (o.tailInhabited.trans ((not_congr cofinal).trans p.tailInhabited.symm))
    (o.tailLeast.trans (least.trans p.tailLeast.symm))
  exact ⟨e.toEquiv, fun _ _ => e.lt_iff_lt, point⟩

theorem OrderLaws.thresholdIso_iff (o : OrderLaws M) (p : OrderLaws N) :
    Nonempty (ThresholdIso o p) ↔ o.tailCase = p.tailCase :=
  ⟨fun ⟨e⟩ => e.tailCase_eq, o.exists_thresholdIso p⟩

/-- The bijection on the actual elements of the two order sorts. -/
theorem model_orderIso (hm : M ⊨ orderTheory) (hn : N ⊨ orderTheory)
    (same : ((model_order_iff M).mp hm).tailCase = ((model_order_iff N).mp hn).tailCase) :
    ∃ f : OrderPoint M ≃ OrderPoint N,
      (∀ x y, Below (f x).val (f y).val ↔ Below x.val y.val) ∧
      (∀ k x, Threshold k (f x).val ↔ Threshold k x.val) := by
  obtain ⟨e⟩ := ((model_order_iff M).mp hm).exists_thresholdIso ((model_order_iff N).mp hn) same
  exact ⟨e.toEquiv, e.below_iff, e.threshold_iff⟩

end

/-- Choose a marked path through m that passes through a near node at
each near level up to m. It suffices to prescribe the last such node. -/
theorem markedThrough_near (nodes : NodeLaws M) (marks : MarkLaws M) (m : ℕ) :
    ∃ p : ℕ → M, MarkedThrough m p ∧ ∀ i ≤ m, NearLevel M i → Near i (p i) := by
  have through (j : ℕ) (hj : j ≤ m) (near : NearLevel M j)
      (last : ∀ i ≤ m, NearLevel M i → i ≤ j) :
      ∃ p : ℕ → M, MarkedThrough m p ∧ ∀ i ≤ m, NearLevel M i → Near i (p i) := by
    obtain ⟨y, hy⟩ := near
    obtain ⟨p, path, eq⟩ := hy.markedThrough nodes marks hj
    subst y
    exact ⟨p, path, fun i hi a => hy.ancestor marks (path.ancestor marks (last i hi a) hj)⟩
  rcases nearLevels_cases nodes marks with all | ⟨k, hk⟩
  · exact through m le_rfl (all m) (fun _ hi _ => hi)
  cases k with
  | zero =>
    obtain ⟨p, path⟩ := exists_markedThrough nodes marks m
    exact ⟨p, path, fun i _ a => (Nat.not_lt_zero i ((hk i).mp a)).elim⟩
  | succ k =>
    exact through (min m k) (min_le_left _ _)
      ((hk _).mpr (Nat.lt_succ_of_le (min_le_right _ _)))
      (fun i hi a => le_min hi (Nat.le_of_lt_succ ((hk i).mp a)))

/-- In the cofinal exceptional case the entire near path can be fixed
before matching diagrams. Any requested height above its cutoff works. -/
theorem finite_near_path (o : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
    (empty : o.tailCase = .empty) (miss : ¬ ∀ i, NearLevel M i) :
    ∃ k : ℕ, ∀ m ≥ k, ∃ p : ℕ → M, MarkedThrough m p ∧
      ∀ i x, Near i x ↔ i < k ∧ x = p i := by
  obtain ⟨k, hk⟩ := (nearLevels_cases nodes marks).resolve_left miss
  refine ⟨k, fun m hm => ?_⟩
  obtain ⟨p, path, near⟩ := markedThrough_near nodes marks m
  refine ⟨p, path, fun i x => ?_⟩
  have onPath (hi : i < k) := near i (hi.le.trans hm) ((hk i).mpr hi)
  constructor
  · intro hx
    have hi := (hk i).mp ⟨x, hx⟩
    exact ⟨hi, hx.unique (onPath hi) o nodes marks (o.tailCase_empty_iff.mp empty)⟩
  · rintro ⟨hi, rfl⟩
    exact onPath hi

/-- Top means every level is near. Zero denotes the empty initial segment. -/
theorem exists_nearHeight (nodes : NodeLaws M) (marks : MarkLaws M) :
    ∃ k : WithTop ℕ, ∀ i : ℕ, NearLevel M i ↔ (i : WithTop ℕ) < k := by
  rcases nearLevels_cases nodes marks with all | ⟨k, hk⟩
  · exact ⟨⊤, fun i => iff_of_true (all i) (WithTop.coe_lt_top i)⟩
  · exact ⟨↑k, fun i => (hk i).trans WithTop.coe_lt_coe.symm⟩

/-- The countable data of the order and near levels in the exceptional
models lemma. Unused elements are counted separately. -/
noncomputable def orderPathCode (o : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M) :
    TailCase × WithTop ℕ :=
  (o.tailCase, (exists_nearHeight nodes marks).choose)

theorem nearLevel_iff_code (o : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M) (i : ℕ) :
    NearLevel M i ↔ (i : WithTop ℕ) < (orderPathCode o nodes marks).2 :=
  (exists_nearHeight nodes marks).choose_spec i

private theorem height_le {a b : WithTop ℕ}
    (h : ∀ i : ℕ, (i : WithTop ℕ) < a → (i : WithTop ℕ) < b) : a ≤ b := by
  by_contra! lt
  cases b using WithTop.recTopCoe with
  | top => exact (not_top_lt lt)
  | coe i => exact lt_irrefl _ (h i lt)

theorem orderPathCode_eq_iff [Countable (OrderPoint M)] [Countable (OrderPoint N)]
    (o : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
    (p : OrderLaws N) (nodes' : NodeLaws N) (marks' : MarkLaws N) :
    orderPathCode o nodes marks = orderPathCode p nodes' marks' ↔
      Nonempty (ThresholdIso o p) ∧ ∀ i, NearLevel M i ↔ NearLevel N i := by
  rw [Prod.ext_iff, o.thresholdIso_iff p]
  refine and_congr Iff.rfl ?_
  constructor
  · intro eq i
    rw [nearLevel_iff_code o nodes marks, nearLevel_iff_code p nodes' marks', eq]
  · intro same
    have lt (i : ℕ) : (i : WithTop ℕ) < (orderPathCode o nodes marks).2 ↔
        (i : WithTop ℕ) < (orderPathCode p nodes' marks').2 := by
      rw [← nearLevel_iff_code, ← nearLevel_iff_code, same i]
    exact le_antisymm (height_le fun i => (lt i).mp) (height_le fun i => (lt i).mpr)

/-- The exceptional models argument applies off this one code. -/
theorem orderPathCode_empty_top_iff (o : OrderLaws M) (nodes : NodeLaws M)
    (marks : MarkLaws M) :
    orderPathCode o nodes marks = (.empty, ⊤) ↔ o.Cofinal ∧ ∀ i, NearLevel M i := by
  rw [Prod.ext_iff]
  refine and_congr o.tailCase_empty_iff ?_
  constructor
  · intro eq i
    exact (nearLevel_iff_code o nodes marks i).mpr (eq.symm ▸ WithTop.coe_lt_top i)
  · intro all
    exact top_unique (height_le fun i _ => (nearLevel_iff_code o nodes marks i).mp (all i))

section

variable {ι : Type*} {A : ι → Type*} [∀ i, lang.Structure (A i)]
    [∀ i, Countable (OrderPoint (A i))] (orders : ∀ i, OrderLaws (A i))

/-- A family of pairwise nonisomorphic orders with named thresholds
has at most three members. -/
theorem finite_threshold_orders
    (separate : ∀ i j, ThresholdIso (orders i) (orders j) → i = j) :
    Finite ι ∧ Nat.card ι ≤ 3 := by
  have inj : Function.Injective (fun i => (orders i).tailCase) := by
    intro i j same
    obtain ⟨e⟩ := (orders i).exists_thresholdIso (orders j) same
    exact separate i j e
  refine ⟨Finite.of_injective _ inj, ?_⟩
  simpa only [Nat.card_eq_fintype_card, TailCase.card] using Nat.card_le_card_of_injective _ inj

/-- Countably many possibilities remain when one also records which
levels are near. The separation hypothesis concerns just these data. -/
theorem countable_order_paths (nodes : ∀ i, NodeLaws (A i)) (marks : ∀ i, MarkLaws (A i))
    (separate : ∀ i j, ThresholdIso (orders i) (orders j) →
      (∀ n, NearLevel (A i) n ↔ NearLevel (A j) n) → i = j) : Countable ι := by
  apply Function.Injective.countable
    (f := fun i => orderPathCode (orders i) (nodes i) (marks i))
  intro i j same
  obtain ⟨⟨e⟩, near⟩ := (orderPathCode_eq_iff (orders i) (nodes i) (marks i)
    (orders j) (nodes j) (marks j)).mp same
  exact separate i j e near

end

end VCSimpler.FO.Auxiliary
