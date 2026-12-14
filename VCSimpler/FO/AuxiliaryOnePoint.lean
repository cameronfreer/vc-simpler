module

public import VCSimpler.FO.AuxiliaryRestriction

/-! # One-point extensions of arbitrary finite diagrams

`Laws.extend_one_point_on` applies S5 to closed subsets P ⊆ Q of a common
carrier. The map on P realizes `Restriction.diagram h Subtype.val`. A
separate `OrderMatchThrough` prescribes every order value in advance.
`Laws.extend_one_point` is the case where Q is the whole finite carrier.
For a root injection use `Laws.extend_one_point_along`, or
`Diagram.extend_one_point` for a concrete truth table. For steps after all order
values have been added, use `OnePoint.extend_same_order` or `Laws.extend_insert`.
The reindexing
into order and non-order lists is internal to the proof.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {A M : Type} [lang.Structure A] [lang.Structure M] {h : ℕ}
  {P Q : Set A} {z : A}

/-- The prescribed order positions need agree only on the retained constants. -/
structure OrderMatchThrough (h : ℕ) (u : {x : A // InOrder x} → M) : Prop where
  injective : Function.Injective u
  mem : ∀ x, InOrder (u x)
  below : ∀ x y, Below (u x) (u y) ↔ Below x.val y.val
  threshold : ∀ i, i ≤ h → ∀ x, Threshold i (u x) ↔ Threshold i x.val

/-- Both sides are closed at the same height. The only new non-order
element is z. Any number of order positions may be new. -/
structure OnePoint (h : ℕ) (P Q : Set A) (z : A) : Prop where
  sub : P ⊆ Q
  root : ClosedThrough h P
  closed : ClosedThrough h Q
  retained : ∀ x ∈ Q, Retained h x
  mem : z ∈ Q
  fresh : z ∉ P
  nonorder : ¬ InOrder z
  cover : ∀ x ∈ Q, x ∈ P ∨ InOrder x ∨ x = z

namespace Restriction

variable {α β : Type} {f : α → A}

/-- Restrict the order of a finite diagram. Only the named points through
height h are needed, so this works without density or endpoint assumptions. -/
private theorem order_of_finite (ord : FiniteOrderLaws h A) (inj : Function.Injective f)
    (c : ClosedThrough h (Set.range f)) :
    letI := (diagram h f).model
    FiniteOrderLaws h α := by
  let _ := (diagram h f).model
  constructor
  · intro s t ne x hx hy
    exact ord.disjoint s t ne _ ((inSort_iff h f s x).mp hx).2 ((inSort_iff h f t x).mp hy).2
  · intro x y lt
    simp only [inOrder_iff h f]
    exact ord.typed _ _ ((below_iff h f x y).mp lt)
  · exact fun x lt => ord.irrefl _ ((below_iff h f x x).mp lt)
  · simp only [below_iff h f]
    exact fun _ _ _ => ord.trans _ _ _
  · intro x y hx hy
    simp only [below_iff h f, ← inj.eq_iff]
    exact ord.linear _ _ ((inOrder_iff h f x).mp hx) ((inOrder_iff h f y).mp hy)
  · intro i x ht
    exact (inOrder_iff h f x).mpr (ord.threshold_mem i _ ((threshold_iff h f i x).mp ht).2)
  · intro i hi
    obtain ⟨t, ht, uniq⟩ := ord.singleton i hi
    obtain ⟨x, rfl⟩ := c.threshold i hi _ ht
    exact ⟨x, (threshold_iff h f i x).mpr ⟨hi, ht⟩,
      fun y hy => inj (uniq _ ((threshold_iff h f i y).mp hy).2)⟩
  · intro i hi x y hx hy
    exact (below_iff h f x y).mpr (ord.increasing i hi _ _
      ((threshold_iff h f i x).mp hx).2 ((threshold_iff h f (i+1) y).mp hy).2)

/-- An injective enumeration of a closed subset of a finite diagram
inherits all the unmarked laws at the same height. -/
theorem finiteLaws_of_finite (src : FiniteLaws h A MapBlockLaws) (inj : Function.Injective f)
    (c : ClosedThrough h (Set.range f)) :
    letI := (diagram h f).model
    FiniteLaws h α MapBlockLaws := by
  let _ := (diagram h f).model
  exact ⟨order_of_finite src.order inj c, nodes src.nodes inj c, weights src.weights inj c,
    typing h src.typing inj, tables h f src.tables, fun n _ hn => maps (src.maps n hn) inj c hn,
    fun n _ hn => mapWeights (src.mapWeights n hn) inj c hn,
    fun n _ hn => blocks (src.blocks n hn) inj hn⟩

/-- Read a realization on any injective list drawn from its range. -/
theorem reindex_match {v : α → M} (hf : Function.Injective f)
    (matchF : (diagram h f).Matches v) {g : β → A} (hg : Function.Injective g)
    (sub : Set.range g ⊆ Set.range f) :
    ∃ w : β → M, (diagram h g).Matches w ∧ ∀ b a, g b = f a → w b = v a := by
  choose e he using (show ∀ b, ∃ a, f a = g b from fun b => sub (Set.mem_range_self b))
  have inj : Function.Injective e := by
    intro x y eq
    apply hg
    rw [← he, ← he, eq]
  refine ⟨v ∘ e, ?_, fun b a eq => congrArg v (hf ((he b).trans eq))⟩
  have comp : f ∘ e = g := funext he
  rw [← comp]
  exact matchF.restrict ⟨e, inj⟩

end Restriction

namespace OnePoint

open ExtensionRequest Restriction

private abbrev Orders (S : Set A) := {x : S // InOrder x.val}
private abbrev Others (S : Set A) := {x : S // ¬ InOrder x.val}

private def asOrder (i : Orders Q) : {x : A // InOrder x} :=
  ⟨i.val.val, i.property⟩

private theorem asOrder_inj : Function.Injective (asOrder (Q := Q)) :=
  fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun a : {x : A // InOrder x} => a.val) e))

private def splitRoot (P : Set A) : Orders P ⊕ Others P ↪ P where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    rintro (i|x) (j|y) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · change i.val = y.val at e
      exact (y.property (e ▸ i.property)).elim
    · change x.val = j.val at e
      exact (x.property (e.symm ▸ j.property)).elim
    · exact congrArg Sum.inr (Subtype.ext e)

private theorem splitRoot_range (P : Set A) :
    Set.range (Subtype.val ∘ splitRoot P : Orders P ⊕ Others P → A) = P := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact (splitRoot P a).property
  · intro hx
    by_cases ho : InOrder x
    · exact ⟨.inl ⟨⟨x,hx⟩,ho⟩,rfl⟩
    · exact ⟨.inr ⟨⟨x,hx⟩,ho⟩,rfl⟩

/-- The S5 list places all order parameters first, then the old non-order
elements, then the single new element. -/
private def listing (P Q : Set A) (z : A) : (Orders Q ⊕ Others P) ⊕ Unit → A :=
  Sum.elim (Sum.elim (fun i => i.val.val) (fun x => x.val.val)) (fun _ => z)

variable (step : OnePoint h P Q z)

include step in
private theorem listing_inj : Function.Injective (listing P Q z) := by
  have ne (i : Orders Q) (x : Others P) : i.val.val ≠ x.val.val :=
    fun e => x.property (e ▸ i.property)
  have neZ (i : Orders Q) : i.val.val ≠ z := fun e => step.nonorder (e ▸ i.property)
  have old (x : Others P) : x.val.val ≠ z := fun e => step.fresh (e ▸ x.val.property)
  rintro ((i|x)|a) ((j|y)|b) eq
  · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext (Subtype.ext eq)))
  · exact (ne i y eq).elim
  · exact (neZ i eq).elim
  · exact (ne j x eq.symm).elim
  · exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext (Subtype.ext eq)))
  · exact (old x eq).elim
  · exact (neZ j eq.symm).elim
  · exact (old y eq.symm).elim
  · exact congrArg Sum.inr (Subsingleton.elim _ _)

include step in
private theorem listing_range : Set.range (listing P Q z) = Q := by
  ext x
  constructor
  · rintro ⟨((i|y)|a),rfl⟩
    · exact i.val.property
    · exact step.sub y.val.property
    · exact step.mem
  · intro hx
    by_cases ho : InOrder x
    · exact ⟨.inl (.inl ⟨⟨x,hx⟩,ho⟩),rfl⟩
    rcases step.cover x hx with hp | o | rfl
    · exact ⟨.inl (.inr ⟨⟨x,hp⟩,ho⟩),rfl⟩
    · exact (ho o).elim
    · exact ⟨.inr (),rfl⟩

private def old : Orders P ↪ Orders Q where
  toFun i := ⟨⟨i.val.val, step.sub i.val.property⟩, i.property⟩
  inj' := fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun i : Orders Q => i.val.val) e))

include step in
private theorem label (a : Others P ⊕ Unit) :
    letI := (diagram h (listing P Q z)).model
    ∃ s : SortTag, s ≠ .order ∧ InSort s (otherPos (U := Orders Q) a) := by
  let _ := (diagram h (listing P Q z)).model
  let b := otherPos (U := Orders Q) a
  have mem : listing P Q z b ∈ Q := step.listing_range.le (Set.mem_range_self b)
  have no : ¬ InOrder b := by
    rw [inOrder_iff]
    cases a with
    | inl x => exact x.property
    | inr _ => exact step.nonorder
  have keep := (retained_iff h (listing P Q z) b).mpr (step.retained _ mem)
  rcases keep with o | ⟨i,_,hx⟩ | ⟨i,_,hx⟩
  · exact (no o).elim
  · exact ⟨.nodes i, by simp, hx⟩
  · exact ⟨.vertices i, by simp, hx⟩

variable (src : FiniteLaws h A MapBlockLaws)

private noncomputable def named (i : Fin (h+1)) : Orders P :=
  let hi := Nat.le_of_lt_succ i.isLt
  let ht := (src.order.singleton i.val hi).choose_spec.1
  ⟨⟨_, step.root.threshold i.val hi _ ht⟩, src.order.threshold_mem _ _ ht⟩

private noncomputable def request : ExtensionRequest (Orders P) (Orders Q) (Others P) where
  old := step.old
  height := h
  named := step.named src
  lt i j := Below i.val.val j.val.val
  sort a := (step.label a).choose
  nonorder a := (step.label a).choose_spec.1
  full := diagram h (listing P Q z)

private theorem ordered : (step.request src).Ordered (fun i => i.val.val) := by
  refine ⟨fun _ _ e => Subtype.ext (Subtype.ext e), fun i => i.property, fun _ _ => Iff.rfl, ?_⟩
  intro i a
  have uniq := src.order.singleton i.val (Nat.le_of_lt_succ i.isLt)
  have named : Threshold i.val ((step.request src).old ((step.request src).named i)).val.val :=
    uniq.choose_spec.1
  exact ⟨fun ht => Subtype.ext (Subtype.ext (uniq.unique ht named)), fun e => e.symm ▸ named⟩

private theorem root_eq :
    (step.request src).root = diagram h (Subtype.val ∘ splitRoot P) := by
  unfold ExtensionRequest.root
  change (diagram h (listing P Q z)).restrict _ = _
  rw [restrict_eq]
  congr 1
  funext x
  cases x <;> rfl

private theorem legal [Finite P] [Finite Q] (pos : 0 < h) :
    (step.request src).Legal MapBlockLaws := by
  refine ⟨pos, rfl, ?_, fun x => (step.label x).choose_spec.2, ?_, ?_⟩
  · exact (ordered_iff (step.request src) step.listing_inj orderPos).mpr (step.ordered src)
  · exact finiteLaws_of_finite src step.listing_inj (by rw [step.listing_range]; exact step.closed)
  · rw [step.root_eq src]
    exact finiteLaws_of_finite src (Subtype.val_injective.comp (splitRoot P).injective)
      (by rw [splitRoot_range]; exact step.root)

variable {u : {x : A // InOrder x} → M} {f : P → M}

private theorem prescribed (ord : OrderMatchThrough h u) :
    (step.request src).Ordered (u ∘ asOrder) := by
  refine ⟨ord.injective.comp asOrder_inj, fun i => ord.mem _, fun i j => ord.below _ _, ?_⟩
  intro i a
  exact (ord.threshold i.val (Nat.le_of_lt_succ i.isLt) (asOrder a)).trans
    ((step.ordered src).2.2.2 i a)

private theorem root_matches {v : Orders Q → M}
    (m : (diagram h (Subtype.val : P → A)).Matches f)
    (agree : ∀ i : Orders P, f i.val = v (step.old i)) :
    (step.request src).root.Matches
      (Sum.elim (v ∘ (step.request src).old) (fun x => f x.val)) := by
  have e : Sum.elim (v ∘ (step.request src).old) (fun x : Others P => f x.val) =
      f ∘ splitRoot P := by
    funext a
    cases a with
    | inl i => exact (agree i).symm
    | inr _ => rfl
  rw [e, step.root_eq]
  exact m.restrict (splitRoot P)

private theorem extend_aux (s5 : M ⊨ legalExtensionTheory MapBlockLaws)
    (pos : 0 < h) (fin : Q.Finite) (m : (diagram h (Subtype.val : P → A)).Matches f)
    (v : Orders Q → M) (ord : (step.request src).Ordered v)
    (agree : ∀ i : Orders P, f i.val = v (step.old i)) :
    ∃ g : Q → M, (diagram h (Subtype.val : Q → A)).Matches g ∧
      (∀ a : P, g ⟨a.val, step.sub a.property⟩ = f a) ∧
      ∀ i : Orders Q, g i.val = v i := by
  let _ := fin.to_subtype
  let _ := (fin.subset step.sub).to_subtype
  have leg := step.legal src pos
  rw [Theory.model_iff] at s5
  have sat := s5 _ leg.mem
  obtain ⟨y,hm⟩ := (leg.realize_iff M).mp sat v (fun x => f x.val)
    ord (step.root_matches src m agree)
  obtain ⟨g,hg,eq⟩ := reindex_match step.listing_inj hm (g := (Subtype.val : Q → A))
    Subtype.val_injective (by rw [Subtype.range_val, step.listing_range])
  refine ⟨g,hg,?_,fun i => eq i.val (.inl (.inl i)) rfl⟩
  intro a
  by_cases ha : InOrder a.val
  · exact (eq _ (.inl (.inl (step.old ⟨a,ha⟩))) rfl).trans (agree ⟨a,ha⟩).symm
  · exact eq _ (.inl (.inr ⟨a,ha⟩)) rfl

include src in
/-- S5 only needs a match on the old diagram and the prescribed order.
In particular the old match has no obligations on tuples using new order values. -/
theorem extend (s5 : M ⊨ legalExtensionTheory MapBlockLaws) (pos : 0 < h) (fin : Q.Finite)
    (m : (diagram h (Subtype.val : P → A)).Matches f)
    (ord : OrderMatchThrough h u)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = u ⟨a.val, ha⟩) :
    ∃ g : Q → M, (diagram h (Subtype.val : Q → A)).Matches g ∧
      (∀ a : P, g ⟨a.val, step.sub a.property⟩ = f a) ∧
      ∀ a : Q, ∀ ha : InOrder a.val, g a = u ⟨a.val, ha⟩ := by
  obtain ⟨g,mg,old,orders⟩ := step.extend_aux src s5 pos fin m (u ∘ asOrder)
    (step.prescribed src ord) (fun i => agree i.val i.property)
  exact ⟨g,mg,old,fun a ha => orders ⟨a,ha⟩⟩

include src in
/-- Once the order has been added, the existing match already supplies
all prescribed values. No order map outside Q is required. -/
theorem extend_same_order (dst : Laws M) (pos : 0 < h) (fin : Q.Finite)
    (same : ∀ x ∈ Q, InOrder x → x ∈ P)
    (m : (diagram h (Subtype.val : P → A)).Matches f) :
    ∃ g : Q → M, (diagram h (Subtype.val : Q → A)).Matches g ∧
      ∀ a : P, g ⟨a.val, step.sub a.property⟩ = f a := by
  let p : Orders Q → P := fun a => ⟨a.val.val, same _ a.val.property a.property⟩
  have old : (letI := (diagram h (Subtype.val : P → A)).model; (step.request src).Ordered p) :=
    (ordered_iff (step.request src) Subtype.val_injective p).mpr (step.ordered src)
  have eq : diagram h (Subtype.val : P → A) = diagram h f := eq_diagram rfl m
  rw [eq] at old
  have ord := (ordered_iff (step.request src) m.1 p).mp old
  obtain ⟨g,mg,ag,_⟩ := step.extend_aux src ((model_legalExtension_iff _ _).mpr dst.extend)
    pos fin m (f ∘ p) ord (fun _ => rfl)
  exact ⟨g,mg,ag⟩

end OnePoint

variable {u : {x : A // InOrder x} → M} {f : P → M}

/-- Extend over a closed intermediate subset, keeping the given global order assignment. -/
theorem Laws.extend_one_point_on (laws : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (fin : Q.Finite) (step : OnePoint h P Q z)
    (m : (Restriction.diagram h (Subtype.val : P → A)).Matches f)
    (ord : OrderMatchThrough h u)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = u ⟨a.val, ha⟩) :
    ∃ g : Q → M, (Restriction.diagram h (Subtype.val : Q → A)).Matches g ∧
      (∀ a : P, g ⟨a.val, step.sub a.property⟩ = f a) ∧
      ∀ a : Q, ∀ ha : InOrder a.val, g a = u ⟨a.val, ha⟩ :=
  step.extend src ((model_legalExtension_iff _ _).mpr laws.extend) pos fin m ord agree

/-- Inserting just one node or vertex. This form is convenient for an
induction over closed intermediate subsets of a diagram. -/
theorem Laws.extend_insert (laws : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (fin : P.Finite) (root : ClosedThrough h P)
    (closed : ClosedThrough h (insert z P)) (retained : ∀ a ∈ insert z P, Retained h a)
    (fresh : z ∉ P) (nonorder : ¬ InOrder z)
    (m : (Restriction.diagram h (Subtype.val : P → A)).Matches f) :
    ∃ g : ↥(insert z P) → M,
      (Restriction.diagram h (Subtype.val : ↥(insert z P) → A)).Matches g ∧
      ∀ a : P, g ⟨a.val, Set.mem_insert_of_mem z a.property⟩ = f a := by
  have step : OnePoint h P (insert z P) z := by
    refine ⟨Set.subset_insert z P, root, closed, retained, Set.mem_insert _ _, fresh, nonorder, ?_⟩
    intro a ha
    exact (Set.mem_insert_iff.mp ha).elim (fun e => .inr (.inr e)) Or.inl
  refine step.extend_same_order src laws pos (fin.insert z) ?_ m
  intro a ha ho
  exact (Set.mem_insert_iff.mp ha).resolve_left (fun e => nonorder (e ▸ ho))

/-- The one-step theorem on an arbitrary finite carrier. The root can omit
order values. Outside the root, only z may be a node or vertex. -/
theorem Laws.extend_one_point [Finite A] (laws : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (retained : ∀ a : A, Retained h a)
    (closed : ClosedThrough h P) (fresh : z ∉ P) (nonorder : ¬ InOrder z)
    (cover : ∀ a : A, a ∈ P ∨ InOrder a ∨ a = z)
    (m : (Restriction.diagram h (Subtype.val : P → A)).Matches f)
    (ord : OrderMatchThrough h u)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = u ⟨a.val, ha⟩) :
    ∃ g : A → M, (Restriction.diagram h (id : A → A)).Matches g ∧
      (∀ a : P, g a.val = f a) ∧ ∀ a : {x : A // InOrder x}, g a.val = u a := by
  have all : ClosedThrough h (Set.univ : Set A) := by
    constructor <;> intros <;> first | exact Set.subset_univ _ | exact Set.mem_univ _
  have step : OnePoint h P Set.univ z :=
    ⟨Set.subset_univ _, closed, all, fun a _ => retained a, Set.mem_univ _, fresh, nonorder,
      fun a _ => cover a⟩
  obtain ⟨g,hg,old,orders⟩ :=
    laws.extend_one_point_on pos src (Set.finite_univ) step m ord agree
  let e : A ↪ (Set.univ : Set A) := ⟨fun a => ⟨a, Set.mem_univ _⟩,
    fun _ _ h => congrArg Subtype.val h⟩
  exact ⟨g ∘ e, hg.restrict e, old, fun a => orders (e a.val) a.property⟩

/-- A root indexed by an arbitrary type can be used directly. Only the
image of its injection into A enters the closure and coverage assumptions. -/
theorem Laws.extend_one_point_along [Finite A] {R : Type} (laws : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (retained : ∀ a : A, Retained h a)
    (e : R ↪ A) (closed : ClosedThrough h (Set.range e)) (fresh : z ∉ Set.range e)
    (nonorder : ¬ InOrder z) (cover : ∀ a : A, a ∈ Set.range e ∨ InOrder a ∨ a = z)
    {v : R → M} (m : (Restriction.diagram h e).Matches v)
    (ord : OrderMatchThrough h u)
    (agree : ∀ a : R, ∀ ha : InOrder (e a), v a = u ⟨e a, ha⟩) :
    ∃ g : A → M, (Restriction.diagram h (id : A → A)).Matches g ∧
      (∀ a : R, g (e a) = v a) ∧ ∀ a : {x : A // InOrder x}, g a.val = u a := by
  obtain ⟨f,mf,eq⟩ := Restriction.reindex_match e.injective m
    (g := (Subtype.val : Set.range e → A)) Subtype.val_injective (by rw [Subtype.range_val])
  have agrees (a : Set.range e) (ha : InOrder a.val) : f a = u ⟨a.val, ha⟩ := by
    rcases a with ⟨_,b,rfl⟩
    exact (eq _ b rfl).trans (agree b ha)
  obtain ⟨g,mg,old,order⟩ :=
    laws.extend_one_point pos src retained closed fresh nonorder cover mf ord agrees
  exact ⟨g,mg,fun a => (old ⟨e a, Set.mem_range_self a⟩).trans (eq _ a rfl),order⟩

/-- Full structures satisfy the bounded laws used for restriction at any
height. It is the diagram construction that deletes the other symbols. -/
theorem Laws.finiteLaws_through (laws : Laws A) (h : ℕ) : FiniteLaws h A MapBlockLaws where
  order :=
    { disjoint := laws.order.disjoint
      typed := laws.order.typed
      irrefl := laws.order.irrefl
      trans := laws.order.trans
      linear := laws.order.linear
      threshold_mem := laws.order.threshold_mem
      singleton := fun i _ => laws.order.singleton i
      increasing := fun i _ => laws.order.increasing i }
  nodes := laws.nodes
  weights := laws.weights
  typing := laws.typing
  tables := laws.tables
  maps i _ _ := laws.maps i
  mapWeights i _ _ := laws.mapWeights i
  blocks i _ _ := laws.blocks i

/-- A match of a closed finite diagram has closed range in the target.
Even the undefined map values are part of the matched diagram. -/
theorem Restriction.closed_range_of_match (src : FiniteLaws h A MapBlockLaws)
    (dst : Laws M) (closed : ClosedThrough h P)
    (m : (Restriction.diagram h (Subtype.val : P → A)).Matches f) :
    ClosedThrough h (Set.range f) := by
  apply (Restriction.matched_iff dst (h := h) rfl m).mp
  exact Restriction.finiteLaws_of_finite src Subtype.val_injective
    (by rw [Subtype.range_val]; exact closed)

/-- A single finite-level move between models, including closure of the
image for the following move in the other direction. Only Q must be finite. -/
theorem OnePoint.extend_in_models (step : OnePoint h P Q z) (src : Laws A) (dst : Laws M)
    (pos : 0 < h) (fin : Q.Finite)
    (m : (Restriction.diagram h (Subtype.val : P → A)).Matches f)
    (ord : OrderMatchThrough h u)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = u ⟨a.val, ha⟩) :
    ∃ g : Q → M, (Restriction.diagram h (Subtype.val : Q → A)).Matches g ∧
      (∀ a : P, g ⟨a.val, step.sub a.property⟩ = f a) ∧
      (∀ a : Q, ∀ ha : InOrder a.val, g a = u ⟨a.val, ha⟩) ∧
      ClosedThrough h (Set.range g) := by
  have bounded := src.finiteLaws_through h
  obtain ⟨g,mg,old,orders⟩ := dst.extend_one_point_on pos bounded fin step m ord agree
  exact ⟨g,mg,old,orders,Restriction.closed_range_of_match bounded dst step.closed mg⟩

namespace Diagram

variable {B R : Type}

/-- Reading the full unmarked stock of a diagram in its own interpretation
recovers the original diagram, including all false entries. -/
theorem eq_restriction_id (D : Diagram B) (hs : D.symbols = unmarkedSymbols h) :
    letI := D.model
    D = Restriction.diagram h (id : B → B) := by
  let _ := D.model
  exact Restriction.eq_diagram hs D.matches_id

/-- Direct S5 for a concrete diagram and an arbitrary enumeration of its
root. The witness agrees with the original realization along e, and with
the prescribed order map on all order points, including the new ones. -/
theorem extend_one_point [Finite B] (D : Diagram B) (hs : D.symbols = unmarkedSymbols h)
    (model : M ⊨ theory) (pos : 0 < h) (e : R ↪ B) {v : R → M}
    (m : (D.restrict e).Matches v) {b : B} (fresh : b ∉ Set.range e) :
    letI := D.model
    FiniteLaws h B MapBlockLaws → (∀ a : B, Retained h a) →
      ClosedThrough h (Set.range e) → ¬ InOrder b →
      (∀ a : B, a ∈ Set.range e ∨ InOrder a ∨ a = b) →
      ∀ u : {x : B // InOrder x} → M, OrderMatchThrough h u →
      (∀ a : R, ∀ ha : InOrder (e a), v a = u ⟨e a, ha⟩) →
      ∃ g : B → M, D.Matches g ∧ (∀ a : R, g (e a) = v a) ∧
        ∀ a : {x : B // InOrder x}, g a.val = u a := by
  let _ := D.model
  intro src retained closed no cover u ord agree
  have root : D.restrict e = Restriction.diagram h e :=
    congrArg (fun d : Diagram B => d.restrict e) (D.eq_restriction_id hs)
  rw [root] at m
  obtain ⟨g,mg,old,order⟩ := ((model_iff M).mp model).extend_one_point_along pos src retained
    e closed fresh no cover m ord agree
  exact ⟨g, (D.eq_restriction_id hs).symm ▸ mg, old, order⟩

end Diagram

end VCSimpler.FO.Auxiliary
