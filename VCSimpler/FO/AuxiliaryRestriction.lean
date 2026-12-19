module

public import VCSimpler.FO.AuxiliaryAxioms
public import VCSimpler.FO.AuxiliaryFiniteClosure
public import VCSimpler.FO.AuxiliaryProjection

/-! # Restricting an auxiliary model to a closed diagram

An enumeration of the selected points pulls back the unmarked relations
through height h. Rows at h survive, while the last retained transport
has source h - 1. Closure supplies the witnesses for the finite laws.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace Restriction

variable {M α : Type} [lang.Structure M] (h : ℕ) (f : α → M)

/-- The diagram on a list of points, with precisely the unmarked stock through h. -/
noncomputable def diagram : Diagram α where
  symbols := unmarkedSymbols h
  truth s a := RelMap s.val.2 (f ∘ a)

theorem diagram_matches (inj : Function.Injective f) : (diagram h f).Matches f :=
  ⟨inj, fun _ _ => Iff.rfl⟩

theorem rel_iff {k : ℕ} (r : lang.Relations k) (a : Fin k → α) :
    (diagram h f).model.RelMap r a ↔ ⟨k, r⟩ ∈ unmarkedSymbols h ∧ RelMap r (f ∘ a) :=
  ⟨fun ⟨hm, hr⟩ => ⟨hm, hr⟩, fun ⟨hm, hr⟩ => ⟨hm, hr⟩⟩

private theorem unary (r : lang.Relations 1) (x : α) :
    (diagram h f).model.RelMap r ![x] ↔ ⟨1, r⟩ ∈ unmarkedSymbols h ∧ RelMap r ![f x] := by
  rw [rel_iff, show f ∘ ![x] = ![f x] by funext i; fin_cases i; rfl]

private theorem binary (r : lang.Relations 2) (x y : α) :
    (diagram h f).model.RelMap r ![x,y] ↔
      ⟨2, r⟩ ∈ unmarkedSymbols h ∧ RelMap r ![f x,f y] := by
  rw [rel_iff, show f ∘ ![x,y] = ![f x,f y] by funext i; fin_cases i <;> rfl]

private theorem ternary (r : lang.Relations 3) (x y u : α) :
    (diagram h f).model.RelMap r ![x,y,u] ↔
      ⟨3, r⟩ ∈ unmarkedSymbols h ∧ RelMap r ![f x,f y,f u] := by
  rw [rel_iff, show f ∘ ![x,y,u] = ![f x,f y,f u] by funext i; fin_cases i <;> rfl]

theorem inSort_iff (s : SortTag) (x : α) :
    letI := (diagram h f).model
    InSort s x ↔ ⟨1, s.symbol⟩ ∈ unmarkedSymbols h ∧ InSort s (f x) :=
  unary h f s.symbol x

theorem inOrder_iff (x : α) :
    letI := (diagram h f).model
    InOrder x ↔ InOrder (f x) :=
  (inSort_iff h f .order x).trans (and_iff_right
    ((mem_unmarkedSymbols h _).mpr ⟨Nat.zero_le _, trivial⟩))

theorem below_iff (x y : α) :
    letI := (diagram h f).model
    Below x y ↔ Below (f x) (f y) :=
  (binary h f ltSymbol x y).trans (and_iff_right
    ((mem_unmarkedSymbols h _).mpr ⟨Nat.zero_le _, trivial⟩))

theorem threshold_iff (i : ℕ) (x : α) :
    letI := (diagram h f).model
    Threshold i x ↔ i ≤ h ∧ Threshold i (f x) :=
  (unary h f _ x).trans (and_congr (thresholdSymbol_mem_iff h i) Iff.rfl)

theorem node_iff (i : ℕ) (x : α) :
    letI := (diagram h f).model
    Node i x ↔ i < h ∧ Node i (f x) := by
  refine (inSort_iff h f (.nodes i) x).trans (and_congr ?_ Iff.rfl)
  rw [mem_unmarkedSymbols]
  cases i <;> exact and_iff_left (by intro e; cases e)

theorem vertex_iff (i : ℕ) (x : α) :
    letI := (diagram h f).model
    Vertex i x ↔ i < h ∧ Vertex i (f x) := by
  refine (inSort_iff h f (.vertices i) x).trans (and_congr ?_ Iff.rfl)
  rw [mem_unmarkedSymbols]
  cases i <;> exact and_iff_left (by intro e; cases e)

theorem parent_iff (i : ℕ) (x y : α) :
    letI := (diagram h f).model
    Parent i x y ↔ i+1 < h ∧ Parent i (f x) (f y) := by
  refine (binary h f (parentSymbol i) x y).trans (and_congr ?_ Iff.rfl)
  rw [mem_unmarkedSymbols]
  exact and_iff_left (by intro e; cases e)

theorem similarity_iff (i : ℕ) (x y u : α) :
    letI := (diagram h f).model
    Similarity i x y u ↔ i < h ∧ Similarity i (f x) (f y) (f u) := by
  refine (ternary h f (similaritySymbol i) x y u).trans (and_congr ?_ Iff.rfl)
  rw [mem_unmarkedSymbols]
  cases i <;> exact and_iff_left (by intro e; cases e)

theorem weight_iff (i : ℕ) (x y u : α) :
    letI := (diagram h f).model
    Weight i x y u ↔ i < h ∧ Weight i (f x) (f y) (f u) := by
  refine (ternary h f (weightSymbol i) x y u).trans (and_congr ?_ Iff.rfl)
  rw [mem_unmarkedSymbols]
  cases i <;> exact and_iff_left (by intro e; cases e)

theorem no_marks (i : ℕ) (x : α) :
    letI := (diagram h f).model
    ¬ Marked i x :=
  Diagram.no_marks (D := diagram h f) (h := h) rfl i x

theorem row_iff (n : ℕ) [NeZero n] (a : Family n (width n) α) (u v : α) :
    letI := (diagram h f).model
    Row n a u v ↔ n ≤ h ∧ Row n (fun i => f ∘ a i) (f u) (f v) :=
  (rel_iff h f (UnsignedCode.ForRule.tableSymbol .factorial n)
    (UnsignedCode.ForRule.pack .factorial a u v)).trans
      (and_congr (tableSymbol_mem_iff h n) (realize_matchesRow a u v f))

theorem transfer_iff (n : ℕ) [NeZero n] (z : α) (a : Fin (width n) → α)
    (y : Fin (width (n+1)) → α) :
    letI := (diagram h f).model
    transfer n z a y ↔ n < h ∧ transfer n (f z) (f ∘ a) (f ∘ y) :=
  (rel_iff h f (transferSymbol n) (transferPack n z a y)).trans
    (and_congr (transferSymbol_mem_iff h n) (MapClause.realize_atom n f z a y))

variable {h f}

theorem order (ord : OrderLaws M) (inj : Function.Injective f)
    (c : ClosedThrough h (Set.range f)) :
    let _ := (diagram h f).model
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
    obtain ⟨t, ht, uniq⟩ := ord.singleton i
    obtain ⟨x, rfl⟩ := c.threshold i hi _ ht
    exact ⟨x, (threshold_iff h f i x).mpr ⟨hi, ht⟩,
      fun y hy => inj (uniq _ ((threshold_iff h f i y).mp hy).2)⟩
  · intro i _ x y hx hy
    exact (below_iff h f x y).mpr (ord.increasing i _ _
      ((threshold_iff h f i x).mp hx).2 ((threshold_iff h f (i+1) y).mp hy).2)

theorem nodes (nd : NodeLaws M) (inj : Function.Injective f)
    (c : ClosedThrough h (Set.range f)) :
    let _ := (diagram h f).model
    NodeLaws α := by
  let _ := (diagram h f).model
  constructor
  · simp only [parent_iff h f, node_iff h f]
    rintro i x p ⟨hi, par⟩
    obtain ⟨hx, hp⟩ := nd.parent_typed _ _ _ par
    exact ⟨⟨hi, hx⟩, Nat.lt_of_succ_lt hi, hp⟩
  · intro i x hx
    obtain ⟨hi, nx⟩ := (node_iff h f (i+1) x).mp hx
    obtain ⟨p, par, uniq⟩ := nd.parent i _ nx
    obtain ⟨q, rfl⟩ := c.parent i hi _ (Set.mem_range_self x) _ par
    exact ⟨q, (parent_iff h f i x q).mpr ⟨hi, par⟩,
      fun r hr => inj (uniq _ ((parent_iff h f i x r).mp hr).2)⟩
  · simp only [similarity_iff h f, node_iff h f, inOrder_iff h f]
    rintro i x y u ⟨hi, sim⟩
    obtain ⟨hx, hy, ne, hu⟩ := nd.similarity_typed _ _ _ _ sim
    exact ⟨⟨hi, hx⟩, ⟨hi, hy⟩, fun e => ne (congrArg f e), hu⟩
  · intro i x y hx hy ne
    obtain ⟨hi, nx⟩ := (node_iff h f i x).mp hx
    obtain ⟨u, sim, uniq⟩ := nd.similarity i _ _ nx ((node_iff h f i y).mp hy).2 (inj.ne ne)
    obtain ⟨v, rfl⟩ := c.similarity i hi _ (Set.mem_range_self x) _ (Set.mem_range_self y) _ sim
    exact ⟨v, (similarity_iff h f i x y v).mpr ⟨hi, sim⟩,
      fun r hr => inj (uniq _ ((similarity_iff h f i x y r).mp hr).2)⟩
  · simp only [similarity_iff h f]
    exact fun _ _ _ _ s => ⟨s.1, nd.symm _ _ _ _ s.2⟩
  · simp only [similarity_iff h f, threshold_iff h f, below_iff h f]
    exact fun _ _ _ _ _ s t => nd.floor _ _ _ _ _ s.2 t.2
  · simp only [similarity_iff h f, below_iff h f]
    exact fun _ _ _ _ _ _ _ a b d => nd.ultrametric _ _ _ _ _ _ _ a.2 b.2 d.2
  · simp only [parent_iff h f, similarity_iff h f, below_iff h f]
    exact fun _ _ _ _ _ _ _ a b d e => nd.monotone _ _ _ _ _ _ _ a.2 b.2 d.2 e.2

theorem weights (wt : WeightLaws M) (inj : Function.Injective f)
    (c : ClosedThrough h (Set.range f)) :
    let _ := (diagram h f).model
    WeightLaws α := by
  let _ := (diagram h f).model
  constructor
  · simp only [vertex_iff h f, weight_iff h f]
    rintro i x y ⟨hi, hx⟩ ⟨_, hy⟩ ne
    obtain ⟨u, hw⟩ := wt.total _ _ _ hx hy (inj.ne ne)
    obtain ⟨v, rfl⟩ := c.weight i hi _ (Set.mem_range_self x) _ (Set.mem_range_self y) _ hw
    exact ⟨v, hi, hw⟩
  · simp only [weight_iff h f, vertex_iff h f, inOrder_iff h f]
    rintro i x y u ⟨hi, hw⟩
    obtain ⟨hx, hy, ne, hu⟩ := wt.typed _ _ _ _ hw
    exact ⟨⟨hi, hx⟩, ⟨hi, hy⟩, fun e => ne (congrArg f e), hu⟩
  · simp only [weight_iff h f]
    exact fun _ _ _ _ hw => ⟨hw.1, wt.symm _ _ _ _ hw.2⟩
  · simp only [weight_iff h f]
    exact fun _ _ _ _ _ a b => inj (wt.unique _ _ _ _ _ a.2 b.2)
  · simp only [weight_iff h f, threshold_iff h f, below_iff h f]
    rintro i x y u ⟨hi, hw⟩
    rcases wt.gap _ _ _ _ hw with low | ⟨t, ht, lt⟩
    · exact .inl ⟨Nat.zero_le _, low⟩
    · obtain ⟨v, rfl⟩ := c.threshold (i+1) hi _ ht
      exact .inr ⟨v, ⟨hi, ht⟩, lt⟩

theorem typing (h : ℕ) (ty : RowTyping M) (inj : Function.Injective f) :
    letI := (diagram h f).model
    RowTyping α := by
  let _ := (diagram h f).model
  intro n _ a u v hr
  obtain ⟨hn, row⟩ := (row_iff h f n a u v).mp hr
  have lvl : n-1 < h := by have := NeZero.ne n; omega
  obtain ⟨vert, light, ⟨j, hj, jn, tj⟩, ⟨k, hk, kn, tk⟩⟩ := ty _ _ _ _ row
  refine ⟨fun i p => (vertex_iff h f _ _).mpr ⟨lvl, vert i p⟩, ?_,
    ⟨j, hj, jn, (threshold_iff h f j u).mpr ⟨jn.trans hn, tj⟩⟩,
    ⟨k, hk, kn, (threshold_iff h f k v).mpr ⟨kn.trans hn, tk⟩⟩⟩
  intro t ht i p r q ne
  exact (weight_iff h f _ _ _ _).mpr
    ⟨lvl, light _ ((threshold_iff h f 0 t).mp ht).2 i p r q (inj.ne ne)⟩

theorem readTable_eq {n m : ℕ} [NeZero n] (hn : n ≤ h) (f : α → M)
    (x : Fin m → α) (t : Fin (n+1) → α) :
    letI := (diagram h f).model
    readTable x t = readTable (f ∘ x) (f ∘ t) := by
  funext a i j
  exact propext ((row_iff h f n (fun r => x ∘ a r) (t i) (t j)).trans (and_iff_right hn))

/-- Even for an empty list of vertices the last threshold bounds the test level. -/
theorem tables (h : ℕ) (f : α → M) {menu : Menu} (tab : TableLaws menu M) :
    letI := (diagram h f).model
    TableLaws menu α := by
  let _ := (diagram h f).model
  intro n m _ bound x t ht light
  have th (i : Fin (n+1)) := (threshold_iff h f i.val (t i)).mp (ht i)
  have hn : n ≤ h := (th (Fin.last n)).1
  rw [readTable_eq hn f]
  exact tab n m bound (f ∘ x) (f ∘ t) (fun i => (th i).2)
    ⟨fun i => ((vertex_iff h f _ _).mp (light.1 i)).2,
      fun i j ne => ((weight_iff h f _ _ _ _).mp (light.2 i j ne)).2⟩

variable {n : ℕ} [NeZero n]

theorem edge_iff (hn : n ≤ h) (f : α → M) (a : Fin (width n) → α) (t : α) :
    letI := (diagram h f).model
    MapClause.EdgeAt n a t ↔ MapClause.EdgeAt n (f ∘ a) (f t) :=
  (row_iff h f n (fun _ => a) t t).trans (and_iff_right hn)

theorem listed_iff (hn : n ≤ h) (inj : Function.Injective f) (a : Fin (width n) → α) (t : α) :
    letI := (diagram h f).model
    MapClause.Listed n a t ↔ MapClause.Listed n (f ∘ a) (f t) := by
  have lvl : n-1 < h := by have := NeZero.ne n; omega
  refine and_congr (edge_iff hn f a t) (and_congr (forall_congr' fun i => ?_) ?_)
  · exact (vertex_iff h f _ _).trans (and_iff_right lvl)
  · exact ⟨fun ha => inj.comp ha, fun ha _ _ e => ha (congrArg f e)⟩

/-- Every ambient output of a retained map on this input has a listing
in the diagram. This includes the tuple at the node for undefinedness. -/
theorem output_iff (c : ClosedThrough h (Set.range f)) (hn : n < h)
    (z : α) (a : Fin (width n) → α) (y : Fin (width (n+1)) → M) :
    letI := (diagram h f).model
    transfer n (f z) (f ∘ a) y ↔ ∃ b, transfer n z a b ∧ y = f ∘ b := by
  constructor
  · intro tr
    have sub := c.transfer n hn _ (Set.mem_range_self z) _ (Set.range_comp_subset_range a f) y tr
    choose b eq using (show ∀ i, ∃ x, f x = y i from fun i => sub (Set.mem_range_self i))
    have e : f ∘ b = y := funext eq
    exact ⟨b, (transfer_iff h f n z a b).mpr ⟨hn, e.symm ▸ tr⟩, e.symm⟩
  · rintro ⟨b, tr, rfl⟩
    exact ((transfer_iff h f n z a b).mp tr).2

theorem maps (maps : MapLaws n M) (inj : Function.Injective f)
    (c : ClosedThrough h (Set.range f)) (hn : n < h) :
    letI := (diagram h f).model
    MapLaws n α := by
  let _ := (diagram h f).model
  constructor
  · intro z a y tr
    obtain ⟨t, hz, ht, ha, out⟩ := maps.typed _ _ _ ((transfer_iff h f n z a y).mp tr).2
    have one : 1 ≤ h := by omega
    obtain ⟨s, rfl⟩ := c.threshold 1 one _ ht
    refine ⟨s, (node_iff h f n z).mpr ⟨hn, hz⟩, (threshold_iff h f 1 s).mpr ⟨one, ht⟩,
      (listed_iff hn.le inj a s).mpr ha, ?_⟩
    rcases out with eq | hy
    · exact .inl (funext fun i => inj (congrFun eq i))
    · exact .inr ((listed_iff (Nat.succ_le_of_lt hn) inj y s).mpr hy)
  · intro z a y tr σ τ
    exact (transfer_iff h f n z _ _).mpr
      ⟨hn, maps.perm _ _ _ ((transfer_iff h f n z a y).mp tr).2 σ τ⟩
  · intro z a y r tr tr'
    obtain ⟨τ, eq⟩ := maps.unique _ _ _ _ ((transfer_iff h f n z a y).mp tr).2
      ((transfer_iff h f n z a r).mp tr').2
    exact ⟨τ, funext fun i => inj (congrFun eq i)⟩
  · rintro z a t ⟨hz, ht, ha⟩
    obtain ⟨y, tr⟩ := maps.total (f z) (f ∘ a) (f t)
      ⟨((node_iff h f n z).mp hz).2, ((threshold_iff h f 1 t).mp ht).2,
        (edge_iff hn.le f a t).mp ha⟩
    obtain ⟨b, hb, _⟩ := (output_iff c hn z a y).mp tr
    exact ⟨b, hb⟩

theorem defined_iff (inj : Function.Injective f) (hn : n < h)
    (z : α) (a : Fin (width n) → α) (y : Fin (width (n+1)) → α) :
    letI := (diagram h f).model
    DefinedTransfer n z a y ↔ DefinedTransfer n (f z) (f ∘ a) (f ∘ y) := by
  refine and_congr ((transfer_iff h f n z a y).trans (and_iff_right hn)) (not_congr ?_)
  exact ⟨fun e => congrArg (f ∘ ·) e, fun e => funext fun i => inj (congrFun e i)⟩

/-- Closure accounts for every candidate for a maximum, including the
default value when the support has fewer than two vertices. -/
theorem weightValues_image (c : ClosedThrough h (Set.range f)) {i : ℕ} (hi : i < h)
    (S : Set α) :
    letI := (diagram h f).model
    weightValues i (f '' S) = f '' weightValues i S := by
  let _ := (diagram h f).model
  ext u
  constructor
  · rintro (low | ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hw⟩)
    · obtain ⟨t, rfl⟩ := c.threshold 0 (Nat.zero_le _) _ low
      exact ⟨t, .inl ((threshold_iff h f 0 t).mpr ⟨Nat.zero_le _, low⟩), rfl⟩
    · obtain ⟨t, rfl⟩ := c.weight i hi _ (Set.mem_range_self x) _ (Set.mem_range_self y) _ hw
      exact ⟨t, .inr ⟨x, hx, y, hy, (weight_iff h f i x y t).mpr ⟨hi, hw⟩⟩, rfl⟩
  · rintro ⟨t, low | ⟨x, hx, y, hy, hw⟩, rfl⟩
    · exact .inl ((threshold_iff h f 0 t).mp low).2
    · exact .inr ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ((weight_iff h f i x y t).mp hw).2⟩

theorem setWeight_iff (inj : Function.Injective f) (c : ClosedThrough h (Set.range f))
    {i : ℕ} (hi : i < h) (S : Set α) (u : α) :
    letI := (diagram h f).model
    SetWeight i S u ↔ SetWeight i (f '' S) (f u) := by
  let _ := (diagram h f).model
  unfold SetWeight
  rw [weightValues_image c hi]
  constructor
  · rintro ⟨mem, mx⟩
    refine ⟨⟨u, mem, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩ lt
    exact mx v hv ((below_iff h f u v).mpr lt)
  · rintro ⟨⟨v, hv, eq⟩, mx⟩
    obtain rfl := inj eq
    exact ⟨hv, fun w hw lt => mx _ ⟨w, hw, rfl⟩ ((below_iff h f _ _).mp lt)⟩

theorem mapWeights (mw : MapWeightLaws n M) (inj : Function.Injective f)
    (c : ClosedThrough h (Set.range f)) (hn : n < h) :
    letI := (diagram h f).model
    MapWeightLaws n α := by
  let _ := (diagram h f).model
  intro z a b y r ha hb u v hu hv lt
  have src := (setWeight_iff inj c (show n-1 < h by omega) _ _).mp hu
  have dst := (setWeight_iff inj c hn _ _).mp hv
  rw [Set.image_union, ← Set.range_comp, ← Set.range_comp] at src dst
  exact mw _ _ _ _ _ ((defined_iff inj hn z a y).mp ha) ((defined_iff inj hn z b r).mp hb)
    _ _ src dst ((below_iff h f u v).mp lt)

theorem blocks (bl : MapBlockLaws n M) (inj : Function.Injective f) (hn : n < h) :
    letI := (diagram h f).model
    MapBlockLaws n α := by
  let _ := (diagram h f).model
  intro z t s a y hs ht tr light
  obtain ⟨⟨src, dst, eq⟩, rows⟩ := bl (f z) (f t) (f s) (fun i => f ∘ a i)
    (fun i => f ∘ y i) ((threshold_iff h f 0 s).mp hs).2 ((threshold_iff h f 1 t).mp ht).2
    (fun i => (defined_iff inj hn z _ _).mp (tr i))
    (fun i j ne => ((weight_iff h f _ _ _ _).mp (light i j fun e => ne (congrArg f e))).2)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨q, hq⟩ := src p ((edge_iff hn.le f _ t).mp hp)
    exact ⟨q, (transfer_iff h f n z _ _).mpr ⟨hn, hq⟩⟩
  · intro q hq
    obtain ⟨p, hp⟩ := dst q ((edge_iff (Nat.succ_le_of_lt hn) f _ t).mp hq)
    exact ⟨p, (transfer_iff h f n z _ _).mpr ⟨hn, hp⟩⟩
  · intro i he
    apply inj.image_injective
    rw [← Set.range_comp, ← Set.range_comp]
    apply eq i
    rw [Set.range_comp, Set.range_comp, he]
  · intro u v
    exact ((row_iff h f n a u v).trans (and_iff_right hn.le)).trans
      ((rows _ _).trans ((row_iff h f (n+1) (Family.pad y) u v).trans
        (and_iff_right (Nat.succ_le_of_lt hn))).symm)

/-- The unmarked rules hold for any injective enumeration with closed range. -/
theorem finiteLaws (laws : Laws M) (inj : Function.Injective f)
    (c : ClosedThrough h (Set.range f)) :
    letI := (diagram h f).model
    FiniteLaws h α MapBlockLaws := by
  let _ := (diagram h f).model
  exact ⟨order laws.order inj c, nodes laws.nodes inj c, weights laws.weights inj c,
    typing h laws.typing inj, tables h f laws.tables, fun n _ => maps (laws.maps n) inj c,
    fun n _ => mapWeights (laws.mapWeights n) inj c, fun n _ => blocks (laws.blocks n) inj⟩

theorem retained_iff (h : ℕ) (f : α → M) (x : α) :
    letI := (diagram h f).model
    Retained h x ↔ Retained h (f x) := by
  simp only [Retained, inOrder_iff h f, node_iff h f, vertex_iff h f, and_self_left]

theorem restrict_eq {β : Type} (h : ℕ) (f : α → M) (g : β → α) :
    (diagram h f).restrict g = diagram h (f ∘ g) := rfl

/-- On a closed subset the concrete carrier is the subtype, with its inclusion
as the realization in the original model. -/
theorem of_closed (laws : Laws M) {D : Set M} (c : ClosedThrough h D) :
    letI := (diagram h (Subtype.val : D → M)).model
    FiniteLaws h D MapBlockLaws :=
  finiteLaws laws Subtype.val_injective (by rw [Subtype.range_val]; exact c)

open FiniteClosure

/-- The induced diagram on the least closed set containing the seed. -/
noncomputable def closure (h : ℕ) (S : Set M) : Diagram ↥(carrier h S) :=
  diagram h Subtype.val

theorem closure_laws (model : M ⊨ theory) (h : ℕ) (S : Set M) :
    letI := (closure h S).model
    FiniteLaws h (carrier h S) MapBlockLaws := by
  have laws := (model_iff M).mp model
  exact of_closed laws (carrier_closed laws.toLocalLaws h S)

/-- A finite retained seed yields a finite unmarked diagram. Its inclusion
realizes the entire signed diagram, and every position has a retained sort. -/
theorem finite_closure (model : M ⊨ theory) (h : ℕ) {S : Set M} (fin : S.Finite)
    (seed : ∀ x ∈ S, Retained h x) :
    (carrier h S).Finite ∧ S ⊆ carrier h S ∧ ClosedThrough h (carrier h S) ∧
    (closure h S).symbols = unmarkedSymbols h ∧ (closure h S).Matches Subtype.val ∧
    (letI := (closure h S).model
     (∀ x : carrier h S, Retained h x) ∧ FiniteLaws h (carrier h S) MapBlockLaws) := by
  have laws := ((model_iff M).mp model).toLocalLaws
  refine ⟨carrier_finite laws h fin, subset_carrier h S, carrier_closed laws h S, rfl,
    diagram_matches h _ Subtype.val_injective, ?_, closure_laws model h S⟩
  exact fun x => (retained_iff h Subtype.val x).mpr (carrier_retained laws seed _ x.property)

theorem nodeBall_iff (inj : Function.Injective f) (c : ClosedThrough h (Set.range f))
    {i : ℕ} (hi : i < h) (z t x : α) :
    letI := (diagram h f).model
    NodeBall i z t x ↔ NodeBall i (f z) (f t) (f x) := by
  let _ := (diagram h f).model
  refine and_congr ((node_iff h f i x).trans (and_iff_right hi))
    (or_congr inj.eq_iff.symm ?_)
  constructor
  · rintro ⟨u, sim, le⟩
    exact ⟨f u, ((similarity_iff h f i z x u).mp sim).2,
      le.imp (congrArg f) (below_iff h f t u).mp⟩
  · rintro ⟨v, sim, le⟩
    obtain ⟨u, rfl⟩ := c.similarity i hi _ (Set.mem_range_self z) _ (Set.mem_range_self x) _ sim
    exact ⟨u, (similarity_iff h f i z x u).mpr ⟨hi, sim⟩,
      le.imp (fun e => inj e) (below_iff h f t u).mpr⟩

/-- The mark symbol is absent. A selected member of the ambient mark
recovers that mark on the diagram by a test using only retained symbols. -/
theorem marked_iff (laws : LocalLaws M) (inj : Function.Injective f)
    (c : ClosedThrough h (Set.range f)) {i : ℕ} (hi : i < h) {z : α}
    (mark : Marked i (f z)) (x : α) :
    letI := (diagram h f).model
    Marked i (f x) ↔ ∃ t, Threshold (i+1) t ∧ NodeBall i z t x := by
  let _ := (diagram h f).model
  rw [laws.marks.ball_iff laws.order mark]
  change NodeBall i (f z) (laws.order.value (i+1)) (f x) ↔ _
  constructor
  · intro ball
    have ht := laws.order.threshold_value (i+1)
    obtain ⟨t, eq⟩ := c.threshold (i+1) hi _ ht
    rw [← eq] at ht ball
    exact ⟨t, (threshold_iff h f _ _).mpr ⟨hi, ht⟩, (nodeBall_iff inj c hi z t x).mpr ball⟩
  · rintro ⟨t, ht, ball⟩
    rw [← (laws.order.threshold_iff _ _).mp ((threshold_iff h f _ _).mp ht).2]
    exact (nodeBall_iff inj c hi z t x).mp ball

/-- At positive height we may first add one member of the last mark.
The finite unmarked diagram then carries a path reading all the marks
on the selected points through that height. -/
theorem finite_marked_closure (model : M ⊨ theory) (pos : 0 < h)
    {S : Set M} (fin : S.Finite) (seed : ∀ x ∈ S, Retained h x) :
    ∃ (D : Set M) (p : ℕ → D), D.Finite ∧ S ⊆ D ∧ ClosedThrough h D ∧
      MarkedThrough (h-1) (Subtype.val ∘ p) ∧
      (letI := (diagram h (Subtype.val : D → M)).model
       FiniteLaws h D MapBlockLaws ∧ (∀ x : D, Retained h x) ∧
       (∀ i < h, Node i (p i)) ∧ (∀ i, i+1 < h → Parent i (p (i+1)) (p i)) ∧
       ∀ i < h, ∀ x : D, Marked i x.val ↔ ∃ t, Threshold (i+1) t ∧ NodeBall i (p i) t x) := by
  have laws := (model_iff M).mp model
  obtain ⟨D, a, fd, sub, keep, c, path, mem⟩ :=
    laws.toLocalLaws.finite_marked_closure pos fin seed
  let p : ℕ → D := fun i => if hi : i < h then ⟨a i, mem i hi⟩ else ⟨a 0, mem 0 pos⟩
  have eq (i : ℕ) (hi : i < h) : (p i).val = a i := by simp [p, hi]
  have mark (i : ℕ) (hi : i < h) : Marked i (p i).val := by
    rw [eq i hi]
    exact path.marked i (by omega)
  have par (i : ℕ) (hi : i+1 < h) : Parent i (p (i+1)).val (p i).val := by
    rw [eq _ hi, eq _ (Nat.lt_of_succ_lt hi)]
    exact path.parent i (by omega)
  have closed : ClosedThrough h (Set.range (Subtype.val : D → M)) := by
    rw [Subtype.range_val]
    exact c
  refine ⟨D, p, fd, sub, c, ⟨fun i hi => mark i (by omega), fun i hi => par i (by omega)⟩,
    of_closed laws c, fun x => (retained_iff h Subtype.val x).mpr (keep _ x.property),
    ?_, ?_, ?_⟩
  · exact fun i hi => (node_iff h Subtype.val i _).mpr ⟨hi, laws.marks.typed _ _ (mark i hi)⟩
  · exact fun i hi => (parent_iff h Subtype.val i _ _).mpr ⟨hi, par i hi⟩
  · exact fun i hi x => marked_iff laws.toLocalLaws Subtype.val_injective closed hi (mark i hi) x

/-- Conversely, totality in the restriction forces closure in the ambient
model. Uniqueness up to permutation suffices for all transport outputs. -/
theorem closed_of_unique
    (single : ∀ i, i ≤ h → ∃! t : M, Threshold i t)
    (nodes : NodeLaws M) (weights : WeightLaws M)
    (maps : ∀ (i : ℕ) [NeZero i], i < h → MapLaws i M) {extra : BlockCondition}
    (L : letI := (diagram h f).model; FiniteLaws h α extra) :
    ClosedThrough h (Set.range f) := by
  let _ := (diagram h f).model
  have threshold (i : ℕ) (hi : i ≤ h) (t : M) (ht : Threshold i t) : t ∈ Set.range f := by
    obtain ⟨u, hu, _⟩ := L.order.singleton i hi
    exact ⟨u, (single i hi).unique ((threshold_iff h f i u).mp hu).2 ht⟩
  refine ⟨?_, ?_, threshold, ?_, ?_⟩
  · rintro i hi _ ⟨x, rfl⟩ p par
    have nx := (nodes.parent_typed _ _ _ par).1
    obtain ⟨q, hq, _⟩ := L.nodes.parent i x ((node_iff h f _ x).mpr ⟨hi, nx⟩)
    exact ⟨q, (nodes.parent i _ nx).unique ((parent_iff h f i x q).mp hq).2 par⟩
  · rintro i _ hi _ ⟨z, rfl⟩ a ha y tr
    choose b eq using (show ∀ j, ∃ x, f x = a j from fun j => ha (Set.mem_range_self j))
    have eb : f ∘ b = a := funext eq
    subst a
    obtain ⟨t, nz, ht, input, _⟩ := (maps i hi).typed _ _ _ tr
    have one : 1 ≤ h := by omega
    obtain ⟨u, rfl⟩ := threshold 1 one _ ht
    obtain ⟨r, hr⟩ := (L.maps i hi).total z b u
      ⟨(node_iff h f i z).mpr ⟨hi, nz⟩, (threshold_iff h f 1 u).mpr ⟨one, ht⟩,
        (edge_iff hi.le f b u).mpr input.1⟩
    obtain ⟨τ, rfl⟩ := (maps i hi).unique _ _ _ _ ((transfer_iff h f i z b r).mp hr).2 tr
    exact Set.range_subset_iff.mpr fun j => ⟨r (τ j), rfl⟩
  · rintro i hi _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ u sim
    obtain ⟨nx, ny, ne, _⟩ := nodes.similarity_typed _ _ _ _ sim
    obtain ⟨v, hv, _⟩ := L.nodes.similarity i x y ((node_iff h f i x).mpr ⟨hi, nx⟩)
      ((node_iff h f i y).mpr ⟨hi, ny⟩) (fun e => ne (congrArg f e))
    exact ⟨v, (nodes.similarity i _ _ nx ny ne).unique
      ((similarity_iff h f i x y v).mp hv).2 sim⟩
  · rintro i hi _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ u wt
    obtain ⟨vx, vy, ne, _⟩ := weights.typed _ _ _ _ wt
    obtain ⟨v, hv⟩ := L.weights.total i x y ((vertex_iff h f i x).mpr ⟨hi, vx⟩)
      ((vertex_iff h f i y).mpr ⟨hi, vy⟩) (fun e => ne (congrArg f e))
    exact ⟨v, weights.unique _ _ _ _ _ ((weight_iff h f i x y v).mp hv).2 wt⟩

theorem closed_of_finiteLaws (laws : LocalLaws M) {extra : BlockCondition}
    (L : letI := (diagram h f).model; FiniteLaws h α extra) :
    ClosedThrough h (Set.range f) :=
  closed_of_unique (fun i _ => laws.order.singleton i) laws.nodes laws.weights
    (fun i _ _ => laws.maps i) L

theorem finiteLaws_iff (laws : Laws M) (inj : Function.Injective f) (h : ℕ) :
    letI := (diagram h f).model
    FiniteLaws h α MapBlockLaws ↔ ClosedThrough h (Set.range f) :=
  ⟨closed_of_finiteLaws laws.toLocalLaws, finiteLaws laws inj⟩

/-- Any realization of a diagram on exactly these symbols gives the same
truth table as the concrete restriction along that realization. -/
theorem eq_diagram {D : Diagram α} (hs : D.symbols = unmarkedSymbols h) (m : D.Matches f) :
    D = diagram h f := by
  rcases D with ⟨sig, truth⟩
  change sig = unmarkedSymbols h at hs
  subst sig
  unfold diagram
  congr 1
  funext s a
  exact propext (m.2 s a).symm

theorem matched_iff (laws : Laws M) {D : Diagram α} (hs : D.symbols = unmarkedSymbols h)
    (m : D.Matches f) :
    letI := D.model
    FiniteLaws h α MapBlockLaws ↔ ClosedThrough h (Set.range f) := by
  rw [eq_diagram hs m]
  exact finiteLaws_iff laws m.1 h

/-- Within the unmarked stock a sort declaration is exactly an ambient
declaration on a retained element. -/
theorem sort_iff (ord : OrderLaws M) (h : ℕ) (f : α → M) (s : SortTag) (x : α) :
    letI := (diagram h f).model
    InSort s x ↔ Retained h (f x) ∧ InSort s (f x) := by
  let _ := (diagram h f).model
  constructor
  · intro hs
    refine ⟨(retained_iff h f x).mp ?_, ((inSort_iff h f s x).mp hs).2⟩
    cases s with
    | order => exact .inl hs
    | nodes i => exact .inr (.inl ⟨i, ((node_iff h f i x).mp hs).1, hs⟩)
    | vertices i => exact .inr (.inr ⟨i, ((vertex_iff h f i x).mp hs).1, hs⟩)
  · rintro ⟨keep, hs⟩
    have same (t : SortTag) (ht : InSort t (f x)) : s = t :=
      Classical.byContradiction fun ne => ord.disjoint s t ne _ hs ht
    rcases keep with ho | ⟨i, hi, hx⟩ | ⟨i, hi, hx⟩
    · rw [same .order ho]
      exact (inOrder_iff h f x).mpr ho
    · rw [same (.nodes i) hx]
      exact (node_iff h f i x).mpr ⟨hi, hx⟩
    · rw [same (.vertices i) hx]
      exact (vertex_iff h f i x).mpr ⟨hi, hx⟩

open ExtensionRequest

variable {I U X : Type} {q : ExtensionRequest I U X}

theorem ordered_iff (q : ExtensionRequest I U X) (inj : Function.Injective f) (u : U → α) :
    letI := (diagram q.height f).model
    q.Ordered u ↔ q.Ordered (f ∘ u) := by
  let _ := (diagram q.height f).model
  have ht (k : Fin (q.height+1)) (i : U) : Threshold k.val (u i) ↔ Threshold k.val (f (u i)) :=
    (threshold_iff q.height f _ _).trans (and_iff_right (Nat.le_of_lt_succ k.isLt))
  simp only [Ordered, inOrder_iff q.height f, below_iff q.height f, ht, Function.comp_apply]
  exact and_congr ⟨fun hu => inj.comp hu, fun hu _ _ e => hu (congrArg f e)⟩ Iff.rfl

/-- For an enumerated one-point extension, S5 legality can be tested in
the ambient model. Only the two ranges require closure checks. -/
theorem legal_iff [Finite I] [Finite U] [Finite X] (laws : Laws M)
    {v : (U ⊕ X) ⊕ Unit → M} (hs : q.full.symbols = unmarkedSymbols q.height)
    (m : q.full.Matches v) :
    q.Legal MapBlockLaws ↔ 0 < q.height ∧ q.Ordered (v ∘ orderPos) ∧
      (∀ x, Retained q.height (v (otherPos x)) ∧ InSort (q.sort x) (v (otherPos x))) ∧
      ClosedThrough q.height (Set.range v) ∧
      ClosedThrough q.height (Set.range (v ∘ q.rootInclusion)) := by
  have full := matched_iff laws hs m
  have root := matched_iff laws (D := q.root) (h := q.height) hs (m.restrict q.rootInclusion)
  have ord : (letI := q.full.model; q.Ordered (orderPos (X := X))) ↔
      q.Ordered (v ∘ orderPos) := by
    rw [eq_diagram hs m]
    exact ordered_iff q m.1 _
  have sorts : (letI := q.full.model; ∀ x, InSort (q.sort x) (otherPos (U := U) x)) ↔
      ∀ x, Retained q.height (v (otherPos x)) ∧ InSort (q.sort x) (v (otherPos x)) := by
    rw [eq_diagram hs m]
    exact forall_congr' fun x => sort_iff laws.order _ _ _ _
  constructor
  · intro leg
    exact ⟨leg.positive, ord.mp leg.ordered, sorts.mp leg.sorts, full.mp leg.full, root.mp leg.root⟩
  · rintro ⟨pos, ho, labels, c, r⟩
    exact ⟨pos, hs, ord.mpr ho, sorts.mpr labels, full.mpr c, root.mpr r⟩

end Restriction

end VCSimpler.FO.Auxiliary
