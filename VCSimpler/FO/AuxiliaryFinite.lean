module

public import VCSimpler.FO.AuxiliaryTheory
public import VCSimpler.FO.AuxiliaryMapWeights

/-! # Finite unmarked diagrams and the extension scheme S5

The stock at height n includes the transition into level n. Omitting marks
and stopping at h therefore keeps exactly the maps from 1 through h − 1.
Both sides of an extension are read as structures, with all omitted relations
empty. In particular a finite order has no obligation to supply t above h.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- All base and transition symbols are retained. Each level drops its mark. -/
def Unmarked : (n : ℕ) → UnsignedCode.stock n → Prop
  | 0, _ => True
  | 1, s => s ≠ UnsignedCode.Level.marked
  | _+2, s => s ≠ Sum.inl UnsignedCode.Level.marked

open scoped Classical in
/-- The full unmarked relational signature through height h, with arities. -/
noncomputable def unmarkedSymbols (h : ℕ) : Finset (Σ k, lang.Relations k) :=
  (Finset.univ.image fun s : Σ n : Fin (h+1), UnsignedCode.stock n.val =>
    (⟨_, ⟨⟨s.1.val, s.2⟩, rfl⟩⟩ : Σ k, lang.Relations k)).filter
      fun s => Unmarked s.2.val.1 s.2.val.2

theorem mem_unmarkedSymbols (h : ℕ) (s : Σ k, lang.Relations k) :
    s ∈ unmarkedSymbols h ↔ s.2.val.1 ≤ h ∧ Unmarked s.2.val.1 s.2.val.2 := by
  classical
  rw [unmarkedSymbols, Finset.mem_filter, Finset.mem_image]
  refine and_congr_left' ?_
  constructor
  · rintro ⟨⟨i, r⟩, _, rfl⟩
    exact Nat.le_of_lt_succ i.isLt
  · rcases s with ⟨_, ⟨⟨n, r⟩, rfl⟩⟩
    intro hn
    exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, r⟩, Finset.mem_univ _, rfl⟩

theorem markSymbol_notMem (h n : ℕ) : ⟨1, markSymbol n⟩ ∉ unmarkedSymbols h := by
  rw [mem_unmarkedSymbols]
  cases n <;> exact fun h => h.2 rfl

theorem thresholdSymbol_mem_iff (h n : ℕ) :
    ⟨1, thresholdSymbol n⟩ ∈ unmarkedSymbols h ↔ n ≤ h := by
  rw [mem_unmarkedSymbols]
  match n with
  | 0 => exact and_iff_left trivial
  | 1 => exact and_iff_left (by intro e; cases e)
  | _+2 => exact and_iff_left (by intro e; cases e)

/-- Rows at the top level are retained, but transport out of it is omitted. -/
theorem tableSymbol_mem_iff (h n : ℕ) [NeZero n] :
    ⟨_, UnsignedCode.ForRule.tableSymbol .factorial n⟩ ∈ unmarkedSymbols h ↔ n ≤ h := by
  rw [mem_unmarkedSymbols]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => cases n <;> exact and_iff_left (by intro e; cases e)

theorem transferSymbol_mem_iff (h n : ℕ) [NeZero n] :
    ⟨_, transferSymbol n⟩ ∈ unmarkedSymbols h ↔ n < h := by
  rw [mem_unmarkedSymbols]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact and_iff_left (by intro e; cases e)

namespace Diagram

variable {α β : Type} (D : Diagram α)

/-- Read the diagram on its listed elements. An omitted relation is false
on every tuple, including tuples with repeated entries. -/
@[instance_reducible]
def model : lang.Structure α where
  RelMap {k} r a := ∃ h : (⟨k, r⟩ : Σ n, lang.Relations n) ∈ D.symbols,
    D.truth ⟨⟨k, r⟩, h⟩ a

theorem matches_id : letI := D.model; D.Matches id := by
  let _ := D.model
  exact ⟨Function.injective_id, fun s _ =>
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨s.property, h⟩⟩⟩

/-- Restriction induces the whole structure, even on omitted symbols. -/
theorem relMap_restrict (f : β → α) {k : ℕ} (r : lang.Relations k) (v : Fin k → β) :
    (D.restrict f).model.RelMap r v ↔ D.model.RelMap r (f ∘ v) := Iff.rfl

variable {D} {h : ℕ}

/-- A realization preserves every positive sort fact of the diagram. -/
theorem Matches.inSort {M : Type*} [lang.Structure M] {v : α → M} (hm : D.Matches v)
    {s : SortTag} {x : α} : (letI := D.model; InSort s x) → InSort s (v x) := by
  rintro ⟨hs, hx⟩
  have hv := (hm.2 ⟨⟨1, s.symbol⟩, hs⟩ ![x]).mpr hx
  change RelMap s.symbol (v ∘ ![x]) at hv
  have eq : v ∘ ![x] = ![v x] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [eq] at hv
  exact hv

theorem symbol_mem (hs : D.symbols = unmarkedSymbols h) {k : ℕ}
    {r : lang.Relations k} {a : Fin k → α} (hr : D.model.RelMap r a) :
    ⟨k, r⟩ ∈ unmarkedSymbols h := hs ▸ hr.choose

theorem no_marks (hs : D.symbols = unmarkedSymbols h) (n : ℕ) (x : α) :
    letI := D.model; ¬ Marked n x :=
  fun hm => markSymbol_notMem h n (symbol_mem hs hm)

theorem threshold_bound (hs : D.symbols = unmarkedSymbols h) {n : ℕ} {x : α} :
    letI := D.model; Threshold n x → n ≤ h :=
  fun ht => (thresholdSymbol_mem_iff h n).mp (symbol_mem hs ht)

theorem node_bound (hs : D.symbols = unmarkedSymbols h) {n : ℕ} {x : α} :
    letI := D.model; Node n x → n < h := by
  intro hx
  have le := ((mem_unmarkedSymbols h _).mp (symbol_mem hs hx)).1
  cases n <;> exact le

theorem vertex_bound (hs : D.symbols = unmarkedSymbols h) {n : ℕ} {x : α} :
    letI := D.model; Vertex n x → n < h := by
  intro hx
  have le := ((mem_unmarkedSymbols h _).mp (symbol_mem hs hx)).1
  cases n <;> exact le

end Diagram

/-- The order part of S1 with only the retained constants. In a diagram
with the specified symbols, `Diagram.threshold_bound` excludes every other one. -/
structure FiniteOrderLaws (h : ℕ) (M : Type) [lang.Structure M] : Prop where
  disjoint : ∀ s t, s ≠ t → ∀ x : M, InSort s x → ¬ InSort t x
  typed : ∀ x y : M, Below x y → InOrder x ∧ InOrder y
  irrefl : ∀ x : M, ¬ Below x x
  trans : ∀ x y z : M, Below x y → Below y z → Below x z
  linear : ∀ x y : M, InOrder x → InOrder y → x = y ∨ Below x y ∨ Below y x
  threshold_mem : ∀ n (x : M), Threshold n x → InOrder x
  singleton : ∀ n, n ≤ h → ∃! x : M, Threshold n x
  increasing : ∀ n, n < h → ∀ x y : M, Threshold n x → Threshold (n+1) y → Below x y

/-- The block part of S4, evaluated on a single source level. -/
abbrev BlockCondition := ∀ (n : ℕ) [NeZero n] (M : Type) [lang.Structure M], Prop

/-- The unmarked rules for a diagram read with omitted symbols empty.
Above the height, node and weight totality are vacuous. A table test there
would require the missing threshold at its own level, even on the empty set. -/
structure FiniteLaws (h : ℕ) (M : Type) [lang.Structure M] (extra : BlockCondition) : Prop where
  order : FiniteOrderLaws h M
  nodes : NodeLaws M
  weights : WeightLaws M
  typing : RowTyping M
  tables : TableLaws admitted M
  maps : ∀ (n : ℕ) [NeZero n], n < h → MapLaws n M
  mapWeights : ∀ (n : ℕ) [NeZero n], n < h → MapWeightLaws n M
  blocks : ∀ (n : ℕ) [NeZero n], n < h → extra n M

namespace ExtensionRequest

variable {I U X : Type}

/-- Position of a prescribed order value, old or new, in the full list. -/
def orderPos (i : U) : (U ⊕ X) ⊕ Unit := .inl (.inl i)

/-- Positions of the old non-order elements and the one new element. -/
def otherPos : X ⊕ Unit → (U ⊕ X) ⊕ Unit
  | .inl x => .inl (.inr x)
  | .inr y => .inr y

/-- The inclusion used to restrict the full diagram to the closed root. -/
def rootInclusion (q : ExtensionRequest I U X) : I ⊕ X ↪ (U ⊕ X) ⊕ Unit where
  toFun z := .inl (Sum.map q.old id z)
  inj' := by
    intro x y
    cases x <;> cases y <;> simp [q.old.injective.eq_iff]

/-- The root is an induced substructure of the full interpretation. -/
def rootEmbedding (q : ExtensionRequest I U X) :
    letI := q.root.model
    letI := q.full.model
    (I ⊕ X) ↪[lang] ((U ⊕ X) ⊕ Unit) := by
  let _ := q.root.model
  let _ := q.full.model
  exact { toEmbedding := q.rootInclusion
          map_fun' := fun {_} f => nomatch f
          map_rel' := fun _ _ => Iff.rfl }

private theorem unary_root (q : ExtensionRequest I U X) (r : lang.Relations 1) (x : I ⊕ X) :
    q.full.model.RelMap r ![q.rootInclusion x] ↔ q.root.model.RelMap r ![x] := by
  have eq : q.rootInclusion ∘ ![x] = ![q.rootInclusion x] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [← eq]
  exact Iff.rfl

private theorem binary_root (q : ExtensionRequest I U X) (r : lang.Relations 2) (x y : I ⊕ X) :
    q.full.model.RelMap r ![q.rootInclusion x, q.rootInclusion y] ↔
      q.root.model.RelMap r ![x, y] := by
  have eq : q.rootInclusion ∘ ![x, y] = ![q.rootInclusion x, q.rootInclusion y] := by
    funext i
    fin_cases i <;> rfl
  rw [← eq]
  exact Iff.rfl

private theorem ternary_root (q : ExtensionRequest I U X) (r : lang.Relations 3)
    (x y z : I ⊕ X) :
    q.full.model.RelMap r ![q.rootInclusion x, q.rootInclusion y, q.rootInclusion z] ↔
      q.root.model.RelMap r ![x, y, z] := by
  have eq : q.rootInclusion ∘ ![x, y, z] =
      ![q.rootInclusion x, q.rootInclusion y, q.rootInclusion z] := by
    funext i
    fin_cases i <;> rfl
  rw [← eq]
  exact Iff.rfl

/-- Every position has an assigned sort, including each new order parameter. -/
def sortAt (q : ExtensionRequest I U X) : (U ⊕ X) ⊕ Unit → SortTag
  | .inl (.inl _) => .order
  | .inl (.inr x) => q.sort (.inl x)
  | .inr y => q.sort (.inr y)

/-- A closed one-element extension at positive height. All order values
are prescribed. The named ones lie in the root by construction. Totality
on the induced root forces closure under parents, values and map outputs,
including the repeated node tuple when a map is undefined. -/
structure Legal [Finite I] [Finite U] [Finite X] (q : ExtensionRequest I U X)
    (extra : BlockCondition) : Prop where
  positive : 0 < q.height
  symbols : q.full.symbols = unmarkedSymbols q.height
  ordered : letI := q.full.model; q.Ordered (orderPos (X := X))
  sorts : letI := q.full.model; ∀ x, InSort (q.sort x) (otherPos (U := U) x)
  full : letI := q.full.model; FiniteLaws q.height ((U ⊕ X) ⊕ Unit) extra
  root : letI := q.root.model; FiniteLaws q.height (I ⊕ X) extra

namespace Legal

variable [Finite I] [Finite U] [Finite X]
variable {extra : BlockCondition} {q : ExtensionRequest I U X} (hq : q.Legal extra)

include hq

theorem root_symbols : q.root.symbols = unmarkedSymbols q.height := hq.symbols

theorem sort_iff (s : SortTag) (x : (U ⊕ X) ⊕ Unit) :
    letI := q.full.model; InSort s x ↔ s = q.sortAt x := by
  let _ := q.full.model
  have hx : InSort (q.sortAt x) x := by
    rcases x with (i | x) | y
    · exact hq.ordered.2.1 i
    · exact hq.sorts (.inl x)
    · exact hq.sorts (.inr y)
  exact ⟨fun hs => Classical.byContradiction fun ne =>
    hq.full.order.disjoint _ _ ne x hs hx, fun e => e.symm ▸ hx⟩

theorem root_sort_iff (s : SortTag) (x : I ⊕ X) :
    letI := q.root.model; InSort s x ↔ s = q.sortAt (q.rootInclusion x) :=
  (q.unary_root s.symbol x).symm.trans (hq.sort_iff _ _)

theorem threshold_iff (k : Fin (q.height+1)) (x : (U ⊕ X) ⊕ Unit) :
    letI := q.full.model; Threshold k.val x ↔ x = orderPos (q.old (q.named k)) := by
  let _ := q.full.model
  have ht := (hq.ordered.2.2.2 k _).mpr rfl
  exact ⟨fun hx => (hq.full.order.singleton _ (Nat.le_of_lt_succ k.isLt)).unique hx ht,
    fun e => e.symm ▸ ht⟩

theorem root_threshold_iff (k : Fin (q.height+1)) (x : I ⊕ X) :
    letI := q.root.model; Threshold k.val x ↔ x = .inl (q.named k) :=
  (q.unary_root (thresholdSymbol k.val) x).symm.trans
    ((hq.threshold_iff k _).trans
      (show q.rootInclusion x = q.rootInclusion (.inl (q.named k)) ↔ _ from
        q.rootInclusion.injective.eq_iff))

theorem root_below_iff (i j : I) :
    letI := q.root.model
    Below (.inl i : I ⊕ X) (.inl j) ↔ q.lt (q.old i) (q.old j) :=
  (q.binary_root ltSymbol _ _).symm.trans (hq.ordered.2.2.1 (q.old i) (q.old j))

theorem parent_iff (n : ℕ) (x : I ⊕ X) (p : (U ⊕ X) ⊕ Unit) :
    letI := q.root.model
    letI := q.full.model
    Parent n (q.rootInclusion x) p ↔ ∃ a, Parent n x a ∧ p = q.rootInclusion a := by
  let _ := q.root.model
  let _ := q.full.model
  constructor
  · intro hp
    have hx := (hq.full.nodes.parent_typed _ _ _ hp).1
    obtain ⟨a, ha, _⟩ := hq.root.nodes.parent n x ((q.unary_root _ _).mp hx)
    exact ⟨a, ha, (hq.full.nodes.parent _ _ hx).unique hp ((q.binary_root _ _ _).mpr ha)⟩
  · rintro ⟨a, ha, rfl⟩
    exact (q.binary_root _ _ _).mpr ha

theorem similarity_iff (n : ℕ) (x y : I ⊕ X) (u : (U ⊕ X) ⊕ Unit) :
    letI := q.root.model
    letI := q.full.model
    Similarity n (q.rootInclusion x) (q.rootInclusion y) u ↔
      ∃ a, Similarity n x y a ∧ u = q.rootInclusion a := by
  let _ := q.root.model
  let _ := q.full.model
  constructor
  · intro hu
    obtain ⟨hx, hy, ne, _⟩ := hq.full.nodes.similarity_typed _ _ _ _ hu
    obtain ⟨a, ha, _⟩ := hq.root.nodes.similarity n x y ((q.unary_root _ _).mp hx)
      ((q.unary_root _ _).mp hy) (fun e => ne (congrArg q.rootInclusion e))
    exact ⟨a, ha, (hq.full.nodes.similarity _ _ _ hx hy ne).unique hu
      ((q.ternary_root _ _ _ _).mpr ha)⟩
  · rintro ⟨a, ha, rfl⟩
    exact (q.ternary_root _ _ _ _).mpr ha

theorem weight_iff (n : ℕ) (x y : I ⊕ X) (u : (U ⊕ X) ⊕ Unit) :
    letI := q.root.model
    letI := q.full.model
    Weight n (q.rootInclusion x) (q.rootInclusion y) u ↔
      ∃ a, Weight n x y a ∧ u = q.rootInclusion a := by
  let _ := q.root.model
  let _ := q.full.model
  constructor
  · intro hu
    obtain ⟨hx, hy, ne, _⟩ := hq.full.weights.typed _ _ _ _ hu
    obtain ⟨a, ha⟩ := hq.root.weights.total n x y ((q.unary_root _ _).mp hx)
      ((q.unary_root _ _).mp hy) (fun e => ne (congrArg q.rootInclusion e))
    exact ⟨a, ha, hq.full.weights.unique _ _ _ _ _ hu ((q.ternary_root _ _ _ _).mpr ha)⟩
  · rintro ⟨a, ha, rfl⟩
    exact (q.ternary_root _ _ _ _).mpr ha

/-- The map on a root input has exactly the root outputs, including all
their enumerations. This also covers the tuple repeating the node. -/
theorem transfer_iff {n : ℕ} [NeZero n] (z : I ⊕ X)
    (a : Fin (width n) → I ⊕ X) (y : Fin (width (n+1)) → (U ⊕ X) ⊕ Unit) :
    letI := q.root.model
    letI := q.full.model
    transfer n (q.rootInclusion z) (q.rootInclusion ∘ a) y ↔
      ∃ b, transfer n z a b ∧ y = q.rootInclusion ∘ b := by
  let _ := q.root.model
  let _ := q.full.model
  constructor
  · intro hy
    have hn := (transferSymbol_mem_iff _ n).mp (Diagram.symbol_mem hq.symbols hy)
    obtain ⟨t, hz, ht, ha, _⟩ := (hq.full.maps n hn).typed _ _ _ hy
    let i : Fin (q.height+1) := ⟨1, Nat.succ_lt_succ hq.positive⟩
    let s : I ⊕ X := .inl (q.named i)
    have ts : Threshold 1 s := (hq.root_threshold_iff i s).mpr rfl
    have eq : t = q.rootInclusion s := (hq.threshold_iff i t).mp ht
    subst t
    have active : MapClause.Active n z a s :=
      ⟨(q.unary_root _ _).mp hz, ts, (MapClause.realize_edge n q.rootInclusion a s).mpr ha.1⟩
    obtain ⟨b, hb⟩ := (hq.root.maps n hn).total _ _ _ active
    have image := (MapClause.realize_atom n q.rootInclusion z a b).mp hb
    obtain ⟨τ, eq⟩ := (hq.full.maps n hn).unique _ _ _ _ image hy
    exact ⟨b ∘ τ, (hq.root.maps n hn).perm _ _ _ hb (Equiv.refl _) τ, eq⟩
  · rintro ⟨b, hb, rfl⟩
    exact (MapClause.realize_atom n q.rootInclusion z a b).mp hb

/-- In a legal request the two diagrams already give the required sorts.
Thus the S5 antecedent only tests the prescribed order and the old diagram. -/
theorem realize_iff (M : Type*) [lang.Structure M] :
    M ⊨ q.sentence ↔ ∀ (u : U → M) (x : X → M), q.Ordered u →
      q.root.Matches (Sum.elim (u ∘ q.old) x) →
      ∃ y : M, q.full.Matches (Sum.elim (Sum.elim u x) (fun _ => y)) := by
  rw [q.realize_iff]
  constructor
  · intro h u x hu hx
    have sorts (i : X) : InSort (q.sort (.inl i)) (x i) :=
      hx.inSort ((hq.root_sort_iff (q.sort (.inl i)) (.inr i)).mpr rfl)
    obtain ⟨y, _, hy⟩ := h u x hu sorts hx
    exact ⟨y, hy⟩
  · intro h u x hu _ hx
    obtain ⟨y, hy⟩ := h u x hu hx
    exact ⟨y, hy.inSort (hq.sorts (.inr ())), hy⟩

end Legal

end ExtensionRequest

/-- S5 ranges over all finite lists, with arbitrary names for the positions. -/
noncomputable def legalExtensionTheory (extra : BlockCondition) : lang.Theory :=
  {σ | ∃ (I U X : Type) (_ : Finite I) (_ : Finite U) (_ : Finite X)
    (q : ExtensionRequest I U X), q.Legal extra ∧ σ = q.sentence}

variable {extra : BlockCondition} {σ : lang.Sentence}

theorem ExtensionRequest.Legal.mem {I U X : Type} [Finite I] [Finite U] [Finite X]
    {q : ExtensionRequest I U X} (hq : q.Legal extra) :
    q.sentence ∈ legalExtensionTheory extra :=
  ⟨I, U, X, inferInstance, inferInstance, inferInstance, q, hq, rfl⟩

/-- The order parameters, even the new ones, precede the single witness. -/
theorem legalExtensionTheory_single_witness (h : σ ∈ legalExtensionTheory extra) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty (n+1), ψ.IsQF ∧ σ = ψ.ex.alls := by
  obtain ⟨I, U, X, fi, fu, fx, q, _, rfl⟩ := h
  exact q.single_witness

theorem legalExtensionTheory_forall_exists (h : σ ∈ legalExtensionTheory extra) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨I, U, X, fi, fu, fx, q, _, rfl⟩ := h
  exact q.forall_exists

theorem model_legalExtension_iff (extra : BlockCondition) (M : Type*) [lang.Structure M] :
    M ⊨ legalExtensionTheory extra ↔
      ∀ (I U X : Type) [Finite I] [Finite U] [Finite X] (q : ExtensionRequest I U X),
        q.Legal extra → q.Holds M := by
  rw [Theory.model_iff]
  constructor
  · intro h I U X fi fu fx q hq
    exact (q.realize_iff M).mp (h _ hq.mem)
  · rintro h σ ⟨I, U, X, fi, fu, fx, q, hq, rfl⟩
    exact (q.realize_iff M).mpr (h I U X q hq)

end VCSimpler.FO.Auxiliary
