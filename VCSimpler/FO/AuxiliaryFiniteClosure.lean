module

public import VCSimpler.FO.AuxiliaryTheory
public import VCSimpler.FO.AuxiliaryMapWeights

/-! # Finite closure through a fixed height

At height h the retained node and vertex indices are strictly below h.
First take all ancestors, then pass upwards once through the vertex
levels using every selected node, then add the order values. Only the
constants use the inclusive bound h.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {M : Type} [lang.Structure M] {h i m n : ℕ} {S D N V : Set M} {x y z : M}

/-- Unused elements and higher sorts are omitted from finite diagrams. -/
def Retained (h : ℕ) (x : M) : Prop :=
  InOrder x ∨ (∃ i < h, Node i x) ∨ ∃ i < h, Vertex i x

/-- Closure of a carrier in the induced structure through height h.
A transfer includes every listing, including the undefined output. -/
structure ClosedThrough (h : ℕ) (D : Set M) : Prop where
  parent : ∀ i, i+1 < h → ∀ x ∈ D, ∀ p, Parent i x p → p ∈ D
  transfer : ∀ (n : ℕ) [NeZero n], n < h → ∀ z ∈ D, ∀ a, Set.range a ⊆ D →
    ∀ y, Auxiliary.transfer n z a y → Set.range y ⊆ D
  threshold : ∀ i, i ≤ h → ∀ t, Threshold i t → t ∈ D
  similarity : ∀ i, i < h → ∀ x ∈ D, ∀ y ∈ D, ∀ u, Similarity i x y u → u ∈ D
  weight : ∀ i, i < h → ∀ x ∈ D, ∀ y ∈ D, ∀ u, Weight i x y u → u ∈ D

theorem ClosedThrough.ancestor (closed : ClosedThrough h D) (p : Ancestor i x m y)
    (hm : m < h) (hy : y ∈ D) : x ∈ D := by
  induction p with
  | refl => exact hy
  | step _ par ih => exact ih (Nat.lt_of_succ_lt hm) (closed.parent _ hm _ hy _ par)

theorem ClosedThrough.truncate (closed : ClosedThrough h D) (le : m ≤ h) :
    ClosedThrough m D where
  parent i hi := closed.parent i (lt_of_lt_of_le hi le)
  transfer n _ lt := closed.transfer n (lt_of_lt_of_le lt le)
  threshold i hi := closed.threshold i (hi.trans le)
  similarity i hi := closed.similarity i (lt_of_lt_of_le hi le)
  weight i hi := closed.weight i (lt_of_lt_of_le hi le)

/-- This covers every finite family weight, including the default on
the empty family. The argument only needs attainment of the maximum. -/
theorem ClosedThrough.setWeight (closed : ClosedThrough h D) (hi : i < h) (sub : S ⊆ D)
    {u : M} (wt : SetWeight i S u) : u ∈ D := by
  rcases wt.1 with low | ⟨x, hx, y, hy, hw⟩
  · exact closed.threshold 0 (Nat.zero_le _) u low
  · exact closed.weight i hi x (sub hx) y (sub hy) u hw

namespace FiniteClosure

private theorem finite_ex {α β : Type} {A : Set α} {P : α → β → Prop} (fin : A.Finite)
    (each : ∀ a ∈ A, {b | P a b}.Finite) : {b | ∃ a ∈ A, P a b}.Finite := by
  simpa only [Set.iUnion_ofPred, exists_prop] using fin.biUnion each

/-- Include the entire parent chain of each selected node in range. -/
def nodes (h : ℕ) (S : Set M) : Set M :=
  {x | ∃ m < h, ∃ y ∈ S, Node m y ∧ ∃ i, Ancestor i x m y}

theorem node_mem (hx : x ∈ S) (hi : i < h) (nx : Node i x) : x ∈ nodes h S :=
  ⟨i, hi, x, hx, nx, i, .refl nx⟩

theorem nodes_typed (hx : x ∈ nodes h S) : ∃ i < h, Node i x := by
  obtain ⟨_, hm, _, _, _, i, p⟩ := hx
  exact ⟨i, lt_of_le_of_lt p.le hm, p.node⟩

theorem nodes_finite (laws : NodeLaws M) (h : ℕ) (fin : S.Finite) :
    (nodes h S).Finite := by
  unfold nodes
  apply finite_ex (Set.finite_lt_nat h)
  intro m _
  apply finite_ex fin
  intro y _
  have each : {x | ∃ i ∈ {i | i ≤ m}, Ancestor i x m y ∧ Node m y}.Finite := by
    apply finite_ex (Set.finite_le_nat m)
    intro i hi
    apply Set.Subsingleton.finite
    rintro a ⟨ha, ny⟩ b ⟨hb, _⟩
    exact (laws.existsUnique_ancestor hi ny).unique ha hb
  apply each.subset
  rintro x ⟨ny, i, p⟩
  exact ⟨i, p.le, p, ny⟩

private theorem node_index (ord : OrderLaws M) (a : Node i x) (b : Node m x) : i = m := by
  by_contra ne
  exact ord.disjoint (.nodes i) (.nodes m) (by simpa using ne) x a b

theorem nodes_ancestor (ord : OrderLaws M) (ny : Node m y) (hy : y ∈ nodes h S)
    (p : Ancestor i x m y) : x ∈ nodes h S := by
  obtain ⟨k, hk, w, hw, nw, j, q⟩ := hy
  obtain rfl := node_index ord ny q.node
  exact ⟨k, hk, w, hw, nw, i, p.trans q⟩

theorem nodes_parent (laws : LocalLaws M) (hy : y ∈ nodes h S) (p : Parent i y x) :
    x ∈ nodes h S := by
  obtain ⟨ny, nx⟩ := laws.nodes.parent_typed _ _ _ p
  exact nodes_ancestor laws.order ny hy ((Ancestor.refl nx).step p)

theorem nodes_least (closed : ClosedThrough h D) (sub : S ⊆ D) : nodes h S ⊆ D := by
  rintro x ⟨_, hm, _, hy, _, _, p⟩
  exact closed.ancestor p hm (sub hy)

/-- New vertices from one step. An undefined output only repeats a node
which is already selected. -/
def images (n : ℕ) [NeZero n] (N V : Set M) : Set M :=
  {x | ∃ z ∈ N, ∃ a ∈ {a | Set.range a ⊆ V},
    ∃ y, DefinedTransfer n z a y ∧ x ∈ Set.range y}

theorem images_finite [NeZero n] (maps : MapLaws n M) (fn : N.Finite) (fv : V.Finite) :
    (images n N V).Finite := by
  have lists : {a : Fin (width n) → M | Set.range a ⊆ V}.Finite := by
    simp only [Set.range_subset_iff]
    exact Set.Finite.pi' fun _ => fv
  unfold images
  apply finite_ex fn
  intro z _
  apply finite_ex lists
  intro a _
  by_cases ex : ∃ y, DefinedTransfer n z a y
  · obtain ⟨y, hy⟩ := ex
    apply (Set.finite_range y).subset
    rintro x ⟨r, hr, hx⟩
    obtain ⟨τ, rfl⟩ := maps.unique _ _ _ _ hy.1 hr.1
    exact Set.range_comp_subset_range τ y hx
  · apply Set.finite_empty.subset
    rintro x ⟨y, hy, _⟩
    exact (ex ⟨y, hy⟩).elim

theorem images_typed [NeZero n] (laws : LocalLaws M) (hx : x ∈ images n N V) :
    Vertex n x := by
  obtain ⟨_, _, _, _, y, hy, i, rfl⟩ := hx
  exact (((laws.maps n).defined_iff laws.order).mp hy).2.2.1 i

/-- With the nodes fixed, each level uses only its original vertices and
the images of the preceding level after closure. -/
def level (N S : Set M) : ℕ → Set M
  | 0 => {x ∈ S | Vertex 0 x}
  | i+1 => {x ∈ S | Vertex (i+1) x} ∪ images (i+1) N (level N S i)

theorem level_finite (laws : LocalLaws M) (fn : N.Finite) (fs : S.Finite) (i : ℕ) :
    (level N S i).Finite := by
  induction i with
  | zero => exact fs.subset fun _ hx => hx.1
  | succ i ih =>
    rw [level]
    refine Set.Finite.union ?_ (images_finite (laws.maps (i+1)) fn ih)
    exact fs.subset fun _ hx => hx.1

theorem level_typed (laws : LocalLaws M) (hx : x ∈ level N S i) : Vertex i x := by
  cases i with
  | zero => exact hx.2
  | succ i => exact hx.elim (fun h => h.2) (images_typed laws)

theorem level_mem (N : Set M) (hx : x ∈ S) (vx : Vertex i x) : x ∈ level N S i := by
  cases i with
  | zero => exact ⟨hx, vx⟩
  | succ i => exact Or.inl ⟨hx, vx⟩

def vertices (h : ℕ) (N S : Set M) : Set M := {x | ∃ i < h, x ∈ level N S i}

theorem vertices_finite (laws : LocalLaws M) (h : ℕ) (fn : N.Finite) (fs : S.Finite) :
    (vertices h N S).Finite :=
  finite_ex (Set.finite_lt_nat h) fun i _ => level_finite laws fn fs i

theorem vertices_typed (laws : LocalLaws M) (hx : x ∈ vertices h N S) :
    ∃ i < h, Vertex i x := by
  obtain ⟨i, hi, hx⟩ := hx
  exact ⟨i, hi, level_typed laws hx⟩

theorem vertices_level (laws : LocalLaws M) (hx : x ∈ vertices h N S) (vx : Vertex i x) :
    x ∈ level N S i := by
  obtain ⟨j, _, hj⟩ := hx
  by_cases e : i = j
  · exact e.symm ▸ hj
  · exact (laws.order.disjoint (.vertices i) (.vertices j) (by simpa using e)
      x vx (level_typed laws hj)).elim

/-- No second pass is needed. Every input to a selected transport is
already present when the step producing its target level is performed. -/
theorem vertices_image (laws : LocalLaws M) [NeZero n] (hn : n < h) (hz : z ∈ N)
    {a : Fin (width n) → M} {r : Fin (width (n+1)) → M}
    (ha : Set.range a ⊆ vertices h N S) (tr : DefinedTransfer n z a r) :
    Set.range r ⊆ vertices h N S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨_, _, _, input, _⟩ := (laws.maps (k+1)).typed _ _ _ tr.1
  have prev : Set.range a ⊆ level N S k := by
    rintro _ ⟨i, rfl⟩
    exact vertices_level laws (ha ⟨i, rfl⟩) (input.2.1 i)
  intro x hx
  exact ⟨k+1, hn, Or.inr ⟨z, hz, a, prev, r, tr, hx⟩⟩

theorem vertices_least (closed : ClosedThrough h D) (sn : N ⊆ D) (ss : S ⊆ D) :
    vertices h N S ⊆ D := by
  suffices aux : ∀ i < h, level N S i ⊆ D by
    rintro _ ⟨i, hi, hx⟩
    exact aux i hi hx
  intro i
  induction i with
  | zero => exact fun _ _ hx => ss hx.1
  | succ i ih =>
    intro hi
    rw [level]
    rintro _ (⟨hx, _⟩ | ⟨z, hz, a, ha, r, tr, hx⟩)
    · exact ss hx
    · exact closed.transfer (i+1) hi z (sn hz) a
        (Set.Subset.trans ha (ih (Nat.lt_of_succ_lt hi))) r tr.1 hx

/-- All the order values forced by the selected nodes and vertices.
The table outputs are among the named thresholds. -/
def orderValues (h : ℕ) (N V : Set M) : Set M :=
  {u | (∃ i ≤ h, Threshold i u) ∨
    (∃ i < h, ∃ x ∈ N, ∃ y ∈ N, Similarity i x y u) ∨
    (∃ i < h, ∃ x ∈ V, ∃ y ∈ V, Weight i x y u)}

omit [lang.Structure M] in
private theorem pair_values_finite (R : ℕ → M → M → M → Prop) (h : ℕ) (fin : S.Finite)
    (uniq : ∀ i x y u v, R i x y u → R i x y v → u = v) :
    {u | ∃ i < h, ∃ x ∈ S, ∃ y ∈ S, R i x y u}.Finite := by
  apply finite_ex (Set.finite_lt_nat h)
  intro i _
  apply finite_ex fin
  intro x _
  apply finite_ex fin
  intro y _
  exact Set.Subsingleton.finite fun u hu v hv => uniq i x y u v hu hv

theorem orderValues_finite (laws : LocalLaws M) (h : ℕ) (fn : N.Finite) (fv : V.Finite) :
    (orderValues h N V).Finite := by
  have constants : {u : M | ∃ i ≤ h, Threshold i u}.Finite := by
    apply finite_ex (Set.finite_le_nat h)
    intro i _
    exact Set.Subsingleton.finite fun u hu v hv => (laws.order.singleton i).unique hu hv
  have sim : ∀ i (x y u v : M), Similarity i x y u → Similarity i x y v → u = v := by
    intro i x y u v hu hv
    obtain ⟨nx, ny, ne, _⟩ := laws.nodes.similarity_typed i x y u hu
    exact (laws.nodes.similarity i x y nx ny ne).unique hu hv
  exact constants.union ((pair_values_finite Similarity h fn sim).union
    (pair_values_finite Weight h fv laws.weights.unique))

theorem orderValues_typed (laws : LocalLaws M) (hx : x ∈ orderValues h N V) : InOrder x := by
  rcases hx with ⟨i, _, hx⟩ | ⟨i, _, a, _, b, _, hx⟩ | ⟨i, _, a, _, b, _, hx⟩
  · exact laws.order.threshold_mem _ _ hx
  · exact (laws.nodes.similarity_typed i a b x hx).2.2.2
  · exact (laws.weights.typed i a b x hx).2.2.2

theorem orderValues_least (closed : ClosedThrough h D) (sn : N ⊆ D) (sv : V ⊆ D) :
    orderValues h N V ⊆ D := by
  rintro u (⟨i, hi, t⟩ | ⟨i, hi, x, hx, y, hy, s⟩ | ⟨i, hi, x, hx, y, hy, w⟩)
  · exact closed.threshold i hi u t
  · exact closed.similarity i hi x (sn hx) y (sn hy) u s
  · exact closed.weight i hi x (sv hx) y (sv hy) u w

/-- Keep the original parameters and add just their forced values.
If all parameters are in retained sorts, the same holds of the result. -/
def carrier (h : ℕ) (S : Set M) : Set M :=
  let N := nodes h S
  let V := vertices h N S
  S ∪ (N ∪ (V ∪ orderValues h N V))

theorem subset_carrier (h : ℕ) (S : Set M) : S ⊆ carrier h S :=
  fun _ hx => .inl hx

theorem carrier_finite (laws : LocalLaws M) (h : ℕ) (fs : S.Finite) :
    (carrier h S).Finite := by
  have fn := nodes_finite laws.nodes h fs
  have fv := vertices_finite laws h fn fs
  exact fs.union (fn.union (fv.union (orderValues_finite laws h fn fv)))

theorem carrier_least (closed : ClosedThrough h D) (sub : S ⊆ D) :
    carrier h S ⊆ D := by
  have sn := nodes_least closed sub
  have sv := vertices_least closed sn sub
  exact Set.union_subset sub (Set.union_subset sn
    (Set.union_subset sv (orderValues_least closed sn sv)))

theorem carrier_retained (laws : LocalLaws M) (seed : ∀ x ∈ S, Retained h x) :
    ∀ x ∈ carrier h S, Retained h x := by
  rintro x (hx | hx | hx | hx)
  · exact seed x hx
  · exact .inr (.inl (nodes_typed hx))
  · exact .inr (.inr (vertices_typed laws hx))
  · exact .inl (orderValues_typed laws hx)

theorem carrier_node (laws : LocalLaws M) (hi : i < h) (hx : x ∈ carrier h S)
    (nx : Node i x) : x ∈ nodes h S := by
  rcases hx with seed | node | vert | val
  · exact node_mem seed hi nx
  · exact node
  · obtain ⟨j, _, vx⟩ := vertices_typed laws vert
    exact (laws.order.disjoint (.nodes i) (.vertices j) (by simp) x nx vx).elim
  · exact (laws.order.disjoint (.nodes i) .order (by simp) x nx (orderValues_typed laws val)).elim

theorem carrier_vertex (laws : LocalLaws M) (hi : i < h) (hx : x ∈ carrier h S)
    (vx : Vertex i x) : x ∈ vertices h (nodes h S) S := by
  rcases hx with seed | node | vert | val
  · exact ⟨i, hi, level_mem _ seed vx⟩
  · obtain ⟨j, _, nx⟩ := nodes_typed node
    exact (laws.order.disjoint (.vertices i) (.nodes j) (by simp) x vx nx).elim
  · exact vert
  · exact (laws.order.disjoint (.vertices i) .order (by simp) x vx (orderValues_typed laws val)).elim

theorem carrier_closed (laws : LocalLaws M) (h : ℕ) (S : Set M) :
    ClosedThrough h (carrier h S) := by
  have values : orderValues h (nodes h S) (vertices h (nodes h S) S) ⊆ carrier h S :=
    fun _ hu => .inr (.inr (.inr hu))
  constructor
  · intro i hi y hy x p
    have ny := (laws.nodes.parent_typed _ _ _ p).1
    exact .inr (.inl (nodes_parent laws (carrier_node laws hi hy ny) p))
  · intro n hn lt z hz a ha r tr
    by_cases eq : r = fun _ => z
    · subst r
      exact Set.range_subset_iff.mpr fun _ => hz
    obtain ⟨_, nz, _, input, _⟩ := (laws.maps n).typed _ _ _ tr
    have selected := carrier_node laws lt hz nz
    have old : Set.range a ⊆ vertices h (nodes h S) S := by
      rintro _ ⟨j, rfl⟩
      exact carrier_vertex laws (lt_of_le_of_lt (Nat.sub_le n 1) lt)
        (ha ⟨j, rfl⟩) (input.2.1 j)
    exact fun _ hx => .inr (.inr (.inl (vertices_image laws lt selected old ⟨tr, eq⟩ hx)))
  · intro i hi t ht
    exact values (.inl ⟨i, hi, ht⟩)
  · intro i hi x hx y hy u sim
    obtain ⟨nx, ny, _⟩ := laws.nodes.similarity_typed _ _ _ _ sim
    exact values (.inr (.inl
      ⟨i, hi, x, carrier_node laws hi hx nx, y, carrier_node laws hi hy ny, sim⟩))
  · intro i hi x hx y hy u wt
    obtain ⟨vx, vy, _⟩ := laws.weights.typed _ _ _ _ wt
    exact values (.inr (.inr
      ⟨i, hi, x, carrier_vertex laws hi hx vx, y, carrier_vertex laws hi hy vy, wt⟩))

theorem carrier_mono (laws : LocalLaws M) (le : m ≤ h) (sub : S ⊆ D) :
    carrier m S ⊆ carrier h D :=
  carrier_least ((carrier_closed laws h D).truncate le) (sub.trans (subset_carrier h D))

theorem carrier_eq (closed : ClosedThrough h S) : carrier h S = S :=
  Set.Subset.antisymm (carrier_least closed (Set.Subset.refl _)) (subset_carrier h S)

theorem carrier_idem (laws : LocalLaws M) (h : ℕ) (S : Set M) :
    carrier h (carrier h S) = carrier h S :=
  carrier_eq (carrier_closed laws h S)

end FiniteClosure

open FiniteClosure

/-- Finite unmarked closure through h in any local model. It is least
among all closed supersets, including infinite ones. -/
theorem LocalLaws.finite_closure (laws : LocalLaws M) (h : ℕ) (fin : S.Finite) :
    (carrier h S).Finite ∧ S ⊆ carrier h S ∧ ClosedThrough h (carrier h S) ∧
      ∀ D : Set M, S ⊆ D → ClosedThrough h D → carrier h S ⊆ D :=
  ⟨carrier_finite laws h fin, subset_carrier h S, carrier_closed laws h S,
    fun _ sub closed => carrier_least closed sub⟩

/-- The parent stage on its own, for a finite selection of nodes. -/
theorem LocalLaws.finite_parent_closure (laws : LocalLaws M) (fin : S.Finite)
    (seed : ∀ x ∈ S, ∃ i < h, Node i x) :
    ∃ N : Set M, N.Finite ∧ S ⊆ N ∧ (∀ x ∈ N, ∃ i < h, Node i x) ∧
      ∀ m (y : M), Node m y → y ∈ N → ∀ i x, Ancestor i x m y → x ∈ N := by
  refine ⟨FiniteClosure.nodes h S, nodes_finite laws.nodes h fin, ?_, fun _ => nodes_typed,
    fun _ _ ny hy _ _ p => nodes_ancestor laws.order ny hy p⟩
  intro x hx
  obtain ⟨i, hi, nx⟩ := seed x hx
  exact node_mem hx hi nx

/-- The upward pass with an arbitrary fixed finite set of nodes. -/
theorem LocalLaws.finite_vertex_closure (laws : LocalLaws M) (fn : N.Finite)
    (fin : S.Finite) (seed : ∀ x ∈ S, ∃ i < h, Vertex i x) :
    ∃ V : Set M, V.Finite ∧ S ⊆ V ∧ (∀ x ∈ V, ∃ i < h, Vertex i x) ∧
      ∀ (n : ℕ) [NeZero n], n < h → ∀ z ∈ N, ∀ a, Set.range a ⊆ V →
        ∀ y, DefinedTransfer n z a y → Set.range y ⊆ V := by
  refine ⟨vertices h N S, vertices_finite laws h fn fin, ?_,
    fun _ => vertices_typed laws, fun _ _ hn _ hz _ ha _ tr => vertices_image laws hn hz ha tr⟩
  intro x hx
  obtain ⟨i, hi, vx⟩ := seed x hx
  exact ⟨i, hi, level_mem _ hx vx⟩

/-- Both order outputs of every positive table entry through h are
already present because they are named thresholds. -/
theorem ClosedThrough.row (closed : ClosedThrough h D) (laws : LocalLaws M)
    [NeZero n] (hn : n ≤ h) {a : Fin n → Fin (width n) → M} {u v : M}
    (pos : Row n a u v) : u ∈ D ∧ v ∈ D := by
  obtain ⟨_, _, ⟨i, _, hi, hu⟩, ⟨j, _, hj, hv⟩⟩ := laws.typing n a u v pos
  exact ⟨closed.threshold i (hi.trans hn) u hu, closed.threshold j (hj.trans hn) v hv⟩

/-- The graph witnesses, including a repeated node for an undefined image,
are available inside the carrier. -/
theorem ClosedThrough.output (closed : ClosedThrough h D) (laws : LocalLaws M)
    [NeZero n] (hn : n < h) (hz : z ∈ D) {a : Fin (width n) → M}
    (ha : Set.range a ⊆ D) {t : M} (act : MapClause.Active n z a t) :
    ∃ y, Auxiliary.transfer n z a y ∧ Set.range y ⊆ D := by
  obtain ⟨y, tr⟩ := (laws.maps n).total _ _ _ act
  exact ⟨y, tr, closed.transfer n hn z hz a ha y tr⟩

/-- To retain a marked path it is enough to include its final node. -/
theorem ClosedThrough.path (closed : ClosedThrough h D) (marks : MarkLaws M)
    {p : ℕ → M} (path : MarkedThrough m p) (hm : m < h) (last : p m ∈ D) :
    ∀ i ≤ m, p i ∈ D :=
  fun _ hi => closed.ancestor (path.ancestor marks hi le_rfl) hm last

/-- A finite set in the retained sorts extends to a finite closed carrier
containing a marked path through the last level. -/
theorem LocalLaws.finite_marked_closure (laws : LocalLaws M) (pos : 0 < h)
    (fin : S.Finite) (seed : ∀ x ∈ S, Retained h x) :
    ∃ (D : Set M) (p : ℕ → M), D.Finite ∧ S ⊆ D ∧ (∀ x ∈ D, Retained h x) ∧
      ClosedThrough h D ∧ MarkedThrough (h-1) p ∧ ∀ i < h, p i ∈ D := by
  obtain ⟨p, path⟩ := exists_markedThrough laws.nodes laws.marks (h-1)
  have lt : h-1 < h := by omega
  have keep : ∀ x ∈ insert (p (h-1)) S, Retained h x := by
    rintro x (rfl | hx)
    · exact .inr (.inl ⟨h-1, lt, laws.marks.typed _ _ (path.marked _ le_rfl)⟩)
    · exact seed _ hx
  obtain ⟨finite, sub, closed, _⟩ := laws.finite_closure h (fin.insert (p (h-1)))
  exact ⟨_, p, finite, fun _ hx => sub (.inr hx), carrier_retained laws keep, closed, path,
    fun i hi => closed.path laws.marks path lt (sub (.inl rfl)) i (by omega)⟩

section Embeddings

open FirstOrder.Language.Structure

variable {P : Type} [lang.Structure P] (e : M ↪[lang] P)

private theorem onUnary (r : lang.Relations 1) (x : M) :
    RelMap r ![e x] ↔ RelMap r ![x] := by
  have eq : e ∘ ![x] = ![e x] := by funext i; fin_cases i; rfl
  rw [← eq, e.map_rel]

private theorem onBinary (r : lang.Relations 2) (x y : M) :
    RelMap r ![e x, e y] ↔ RelMap r ![x, y] := by
  have eq : e ∘ ![x, y] = ![e x, e y] := by funext i; fin_cases i <;> rfl
  rw [← eq, e.map_rel]

private theorem onTernary (r : lang.Relations 3) (x y z : M) :
    RelMap r ![e x, e y, e z] ↔ RelMap r ![x, y, z] := by
  have eq : e ∘ ![x, y, z] = ![e x, e y, e z] := by funext i; fin_cases i <;> rfl
  rw [← eq, e.map_rel]

private theorem onSort (s : SortTag) (x : M) : InSort s (e x) ↔ InSort s x :=
  onUnary e s.symbol x

private theorem onFormula {φ : lang.Formula M} (qf : φ.IsQF) :
    φ.Realize e ↔ φ.Realize id := by
  have eq := qf.realize_embedding e (v := id) (xs := default)
  rw [Formula.boundedFormula_realize_eq_realize, Formula.boundedFormula_realize_eq_realize] at eq
  exact eq

private theorem onEdge [NeZero n] (a : Fin (width n) → M) (t : M) :
    MapClause.EdgeAt n (e ∘ a) (e t) ↔ MapClause.EdgeAt n a t := by
  have eq := onFormula e (MapClause.edge_qf n a t)
  rw [MapClause.realize_edge, MapClause.realize_edge] at eq
  exact eq

private theorem onTransfer [NeZero n] (z : M) (a : Fin (width n) → M)
    (r : Fin (width (n+1)) → M) :
    transfer n (e z) (e ∘ a) (e ∘ r) ↔ transfer n z a r := by
  have eq := onFormula e (MapClause.atom_qf n z a r)
  rw [MapClause.realize_atom, MapClause.realize_atom] at eq
  exact eq

/-- Inverse images are closed by preservation of the relevant atoms. -/
theorem ClosedThrough.preimage {T : Set P} (closed : ClosedThrough h T) :
    ClosedThrough h (e ⁻¹' T) := by
  constructor
  · intro i hi x hx p par
    exact closed.parent i hi (e x) hx (e p) ((onBinary e (parentSymbol i) x p).mpr par)
  · intro n _ hn z hz a ha r tr
    have sub : Set.range (e ∘ a) ⊆ T :=
      Set.range_subset_iff.mpr fun j => ha ⟨j, rfl⟩
    have out := closed.transfer n hn (e z) hz (e ∘ a) sub (e ∘ r) ((onTransfer e z a r).mpr tr)
    exact Set.range_subset_iff.mpr fun j => out ⟨j, rfl⟩
  · intro i hi t ht
    exact closed.threshold i hi (e t) ((onUnary e (thresholdSymbol i) t).mpr ht)
  · intro i hi x hx y hy u sim
    exact closed.similarity i hi (e x) hx (e y) hy (e u)
      ((onTernary e (similaritySymbol i) x y u).mpr sim)
  · intro i hi x hx y hy u wt
    exact closed.weight i hi (e x) hx (e y) hy (e u)
      ((onTernary e (weightSymbol i) x y u).mpr wt)

/-- In a second local model there are no new outputs over an embedded
closed carrier. The source supplies a tuple even when the map is undefined,
and every target output is a reordering of that tuple. -/
theorem ClosedThrough.image (closed : ClosedThrough h D) (src : LocalLaws M)
    (dst : LocalLaws P) : ClosedThrough h (e '' D) := by
  constructor
  · rintro i hi _ ⟨x, hx, rfl⟩ p par
    have nx := (dst.nodes.parent_typed i _ _ par).1
    obtain ⟨q, hq, _⟩ := src.nodes.parent i x ((onSort e (.nodes (i+1)) x).mp nx)
    exact ⟨q, closed.parent i hi x hx q hq,
      (dst.nodes.parent i _ nx).unique ((onBinary e (parentSymbol i) x q).mpr hq) par⟩
  · rintro n inst hn _ ⟨z, hz, rfl⟩ a ha y tr
    choose b hb eq using Set.range_subset_iff.mp ha
    have eb : e ∘ b = a := funext eq
    subst a
    obtain ⟨t, nz, ht, input, _⟩ := (dst.maps n).typed _ _ _ tr
    have et : t = e (src.order.value 1) := (dst.order.singleton 1).unique ht
      ((onUnary e (thresholdSymbol 1) _).mpr (src.order.threshold_value 1))
    subst t
    have act : MapClause.Active n z b (src.order.value 1) :=
      ⟨(onSort e (.nodes n) z).mp nz, src.order.threshold_value 1, (onEdge e b _).mp input.1⟩
    obtain ⟨r, hr, sub⟩ := closed.output src hn hz (Set.range_subset_iff.mpr hb) act
    obtain ⟨τ, rfl⟩ := (dst.maps n).unique _ _ _ _ ((onTransfer e z b r).mpr hr) tr
    exact Set.range_subset_iff.mpr fun j => ⟨r (τ j), sub ⟨τ j, rfl⟩, rfl⟩
  · intro i hi t ht
    have witness := src.order.threshold_value i
    exact ⟨_, closed.threshold i hi _ witness,
      (dst.order.singleton i).unique ((onUnary e (thresholdSymbol i) _).mpr witness) ht⟩
  · rintro i hi _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u sim
    obtain ⟨nx, ny, ne, _⟩ := dst.nodes.similarity_typed i _ _ _ sim
    obtain ⟨v, hv, _⟩ := src.nodes.similarity i x y ((onSort e (.nodes i) x).mp nx)
      ((onSort e (.nodes i) y).mp ny) (fun eq => ne (congrArg e eq))
    exact ⟨v, closed.similarity i hi x hx y hy v hv,
      (dst.nodes.similarity i _ _ nx ny ne).unique
        ((onTernary e (similaritySymbol i) x y v).mpr hv) sim⟩
  · rintro i hi _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u wt
    obtain ⟨vx, vy, ne, _⟩ := dst.weights.typed i _ _ _ wt
    obtain ⟨v, hv⟩ := src.weights.total i x y ((onSort e (.vertices i) x).mp vx)
      ((onSort e (.vertices i) y).mp vy) (fun eq => ne (congrArg e eq))
    exact ⟨v, closed.weight i hi x hx y hy v hv,
      dst.weights.unique i _ _ _ _ ((onTernary e (weightSymbol i) x y v).mpr hv) wt⟩

/-- Computing finite-height closure commutes with first-order embeddings
of local models. No surjectivity assumption on the order is needed. -/
theorem FiniteClosure.carrier_image (src : LocalLaws M) (dst : LocalLaws P)
    (h : ℕ) (S : Set M) : carrier h (e '' S) = e '' carrier h S := by
  apply Set.Subset.antisymm
  · exact carrier_least ((carrier_closed src h S).image e src dst)
      (Set.image_mono (subset_carrier h S))
  · apply Set.image_subset_iff.mpr
    exact carrier_least ((carrier_closed dst h (e '' S)).preimage e)
      (Set.image_subset_iff.mp (subset_carrier h (e '' S)))

end Embeddings

end VCSimpler.FO.Auxiliary
