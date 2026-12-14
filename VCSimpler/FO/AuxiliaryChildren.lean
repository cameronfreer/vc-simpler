module

public import VCSimpler.FO.AuxiliaryAxioms
public import VCSimpler.FO.AuxiliaryProjection
public import VCSimpler.FO.AuxiliaryFiniteClosure

/-! # Children at prescribed similarity from S5

Take the ancestors of the old child and of the other parent. There is
only one old node at the top occupied level. Project the new child onto
that node, changing just its parent and the similarity between the two
children. The order includes every named threshold through k.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace Children

open FiniteClosure

variable {M A : Type}

/-- Parameters of one instance of the child clause, before using S5. -/
structure Data (M : Type) [lang.Structure M] where
  laws : LocalLaws M
  n : ℕ
  k : ℕ
  high : n+1 < k
  c : M
  x : M
  u : M
  s : M
  t : M
  par : Parent n u c
  sim : Similarity n c x s
  th : Threshold k t
  le : t = s ∨ Below t s

private theorem map_one (v : A → M) (a : A) : v ∘ ![a] = ![v a] := by
  funext j
  fin_cases j
  rfl

private theorem map_two (v : A → M) (a b : A) : v ∘ ![a,b] = ![v a,v b] := by
  funext j
  fin_cases j <;> rfl

private theorem map_three (v : A → M) (a b z : A) : v ∘ ![a,b,z] = ![v a,v b,v z] := by
  funext j
  fin_cases j <;> rfl

variable [lang.Structure M]

namespace Data

variable (d : Data M)

/-- Both chains, identifying their common ancestors. -/
def nodeSet := nodes (d.n+2) ({d.u, d.x} : Set M)

/-- Retain just the named thresholds and similarities on the two chains. -/
def orderSet := orderValues d.k d.nodeSet ∅

private theorem node_u : Node (d.n+1) d.u := (d.laws.nodes.parent_typed _ _ _ d.par).1
private theorem node_x : Node d.n d.x := (d.laws.nodes.similarity_typed _ _ _ _ d.sim).2.1
private theorem u_mem : d.u ∈ d.nodeSet := node_mem (by simp) (by omega) d.node_u
private theorem x_mem : d.x ∈ d.nodeSet := node_mem (by simp) (by omega) d.node_x

private theorem nodes_finite_set : d.nodeSet.Finite := nodes_finite d.laws.nodes _ (by simp)
private theorem order_finite_set : d.orderSet.Finite :=
  orderValues_finite d.laws _ d.nodes_finite_set Set.finite_empty

include d in
private theorem index {i j : ℕ} {a : M} (hi : Node i a) (hj : Node j a) : i = j := by
  by_contra ne
  exact d.laws.order.disjoint (.nodes i) (.nodes j) (by simpa using ne) a hi hj

/-- Of the two chains, only the one ending at u reaches level n+1. -/
private theorem top {a : M} (ha : a ∈ d.nodeSet) (na : Node (d.n+1) a) : a = d.u := by
  obtain ⟨m, hm, y, hy, ny, i, p⟩ := ha
  have ei := d.index na p.node
  have := p.le
  subst i
  have em : m = d.n+1 := by omega
  subst m
  rcases Set.mem_insert_iff.mp hy with rfl | h
  · exact p.eq
  · have e : y = d.x := h
    rw [e] at ny
    exact False.elim (Nat.succ_ne_self _ (d.index ny d.node_x))

open scoped Classical in
/-- For a tuple projected onto the old elements, f records the positions
of the fresh child. Replace its parent and insert the one new off-diagonal
similarity in both directions. -/
def adjust : (l : ℕ) → lang.Relations l → (Fin l → M) → (Fin l → Prop) → Prop
  | 2, r, v, f => if r = parentSymbol d.n ∧ f 0 then v 1 = d.x else RelMap r v
  | 3, r, v, f => RelMap r v ∨ r = similaritySymbol (d.n+1) ∧
      v 0 = d.u ∧ v 1 = d.u ∧ f 0 ≠ f 1 ∧ v 2 = d.t
  | _, r, v, _ => RelMap r v

noncomputable def diagram (v : A → M) (f : A → Prop) : Diagram A where
  symbols := unmarkedSymbols d.k
  truth r a := d.adjust _ r.val.2 (v ∘ a) (f ∘ a)

private theorem old (l : ℕ) (r : lang.Relations l) (a : Fin l → M) :
    d.adjust l r a (fun _ => False) ↔ RelMap r a := by
  match l with
  | 0 | 1 | 2 | 3 | _+4 => simp [adjust]

private theorem unchanged {l : ℕ} (r : lang.Relations l) (a : Fin l → M) (f : Fin l → Prop)
    (p : r.val ≠ (parentSymbol d.n).val) (s : r.val ≠ (similaritySymbol (d.n+1)).val) :
    d.adjust l r a f ↔ RelMap r a := by
  match l with
  | 0 | 1 | _+4 => rfl
  | 2 =>
    have ne : r ≠ parentSymbol d.n := fun e => p (congrArg Subtype.val e)
    simp [adjust, ne]
  | 3 =>
    have ne : r ≠ similaritySymbol (d.n+1) := fun e => s (congrArg Subtype.val e)
    simp [adjust, ne]

end Data

/-- Both the root and the extension project onto the same old elements.
The function v is this projection. The predicate f distinguishes the fresh
position from the old child with the same projection. -/
structure View (d : Data M) (A : Type) where
  v : A → M
  f : A → Prop
  mem : ∀ a, v a ∈ d.orderSet ∨ v a ∈ d.nodeSet
  onto : ∀ y, y ∈ d.orderSet ∨ y ∈ d.nodeSet → ∃ a, v a = y
  inj : ∀ a b, v a = v b → f a = f b → a = b
  fresh : ∀ a, f a → v a = d.u

namespace View

variable {d : Data M} (w : View d A)

noncomputable abbrev model := (d.diagram w.v w.f).model

open scoped Classical

private theorem rel {l : ℕ} (r : lang.Relations l) (a : Fin l → A) :
    w.model.RelMap r a ↔ ⟨l, r⟩ ∈ unmarkedSymbols d.k ∧
      d.adjust l r (w.v ∘ a) (w.f ∘ a) := by
  exact ⟨fun ⟨h, p⟩ => ⟨h, p⟩, fun ⟨h, p⟩ => ⟨h, p⟩⟩

private theorem node_mem {i : ℕ} {a : A} (ha : Node i (w.v a)) : w.v a ∈ d.nodeSet := by
  rcases w.mem a with o | n
  · exact (d.laws.order.disjoint .order (.nodes i) (by simp) _
      (orderValues_typed d.laws o) ha).elim
  · exact n

private theorem bound {i : ℕ} {a : A} (ha : Node i (w.v a)) : i ≤ d.n+1 := by
  obtain ⟨j, hj, nj⟩ := nodes_typed (w.node_mem ha)
  rw [d.index ha nj]
  exact Nat.le_of_lt_succ hj

private theorem notVertex (i : ℕ) (a : A) : ¬ Vertex i (w.v a) := by
  rcases w.mem a with o | n
  · exact d.laws.order.disjoint .order (.vertices i) (by simp) _
      (orderValues_typed d.laws o)
  obtain ⟨j, _, hj⟩ := nodes_typed n
  exact d.laws.order.disjoint (.nodes j) (.vertices i) (by simp) _ hj

private theorem eq_of_order {a b : A} (ha : InOrder (w.v a)) (e : w.v a = w.v b) : a = b := by
  have no (z : A) (hz : InOrder (w.v z)) : ¬ w.f z := by
    intro f
    rw [w.fresh z f] at hz
    exact d.laws.order.disjoint .order (.nodes _) (by simp) _ hz d.node_u
  exact w.inj _ _ e (propext (iff_of_false (no a ha) (no b (e ▸ ha))))

private theorem eq_of_lower {i : ℕ} {a b : A} (ha : Node i (w.v a)) (hi : i ≤ d.n)
    (e : w.v a = w.v b) : a = b := by
  have no (z : A) (hz : Node i (w.v z)) : ¬ w.f z := by
    intro f
    rw [w.fresh z f] at hz
    have := d.index hz d.node_u
    omega
  exact w.inj _ _ e (propext (iff_of_false (no a ha) (no b (e ▸ ha))))

private theorem ord (a : A) : letI := w.model; InOrder a ↔ InOrder (w.v a) := by
  let _ := w.model
  unfold InOrder InSort
  rw [w.rel, mem_unmarkedSymbols]
  rw [map_one]
  exact and_iff_right ⟨Nat.zero_le _, trivial⟩

private theorem node (i : ℕ) (a : A) : letI := w.model; Node i a ↔ Node i (w.v a) := by
  let _ := w.model
  unfold Node InSort
  rw [w.rel, mem_unmarkedSymbols]
  rw [map_one]
  refine and_iff_right_of_imp ?_
  intro ha
  have le := (w.bound (i := i) (a := a) ha).trans_lt d.high
  cases i <;> exact ⟨le, by intro eq; cases eq⟩

private theorem vertex (i : ℕ) (a : A) : letI := w.model; ¬ Vertex i a := by
  let _ := w.model
  unfold Vertex InSort
  rw [w.rel]
  rw [map_one]
  exact fun h => w.notVertex i a h.2

private theorem below (a b : A) : letI := w.model; Below a b ↔ Below (w.v a) (w.v b) := by
  let _ := w.model
  unfold Below
  rw [w.rel, mem_unmarkedSymbols]
  rw [map_two, d.unchanged _ _ _ (by intro eq; cases eq) (by intro eq; cases eq)]
  exact and_iff_right ⟨Nat.zero_le _, trivial⟩

private theorem threshold (i : ℕ) (a : A) :
    letI := w.model; Threshold i a ↔ i ≤ d.k ∧ Threshold i (w.v a) := by
  let _ := w.model
  unfold Threshold
  rw [w.rel, thresholdSymbol_mem_iff]
  rw [map_one]
  rfl

private theorem parent (i : ℕ) (a b : A) :
    letI := w.model
    Parent i a b ↔ (w.f a ∧ i = d.n ∧ w.v b = d.x) ∨
      (¬ w.f a ∧ Parent i (w.v a) (w.v b)) := by
  let _ := w.model
  unfold Parent
  rw [w.rel, mem_unmarkedSymbols]
  have pe : parentSymbol i = parentSymbol d.n ↔ i = d.n := by
    refine ⟨fun eq => ?_, fun eq => eq ▸ rfl⟩
    exact Nat.succ.inj (Nat.succ.inj (congrArg (fun r => r.val.1) eq))
  rw [map_two, Data.adjust]
  simp only [pe]
  change (i+2 ≤ d.k ∧ _) ∧ (if i = d.n ∧ w.f a then w.v b = d.x else
    Parent i (w.v a) (w.v b)) ↔ _
  have bound (p : Parent i (w.v a) (w.v b)) : i = d.n ∨ ¬ w.f a := by
    by_cases f : w.f a
    · have na := (d.laws.nodes.parent_typed _ _ _ p).1
      rw [w.fresh _ f] at na
      exact .inl (Nat.succ.inj (d.index na d.node_u))
    · exact .inr f
  split
  · next h =>
      refine ⟨fun r => .inl ⟨h.2,h.1,r.2⟩, fun r => ⟨⟨h.1.symm ▸ d.high, by intro e; cases e⟩, ?_⟩⟩
      exact (r.resolve_right (fun k => k.1 h.2)).2.2
  · next h =>
      constructor
      · rintro ⟨_,p⟩
        exact .inr ⟨fun f => h ⟨(bound p).resolve_right (not_not.mpr f),f⟩, p⟩
      · intro r
        have p := (r.resolve_left fun k => h ⟨k.2.1,k.1⟩).2
        have le := w.bound (d.laws.nodes.parent_typed _ _ _ p).1
        exact ⟨⟨le.trans_lt d.high, by intro e; cases e⟩,p⟩

/-- Similarities on old pairs plus the new pair at the top occupied level. -/
def Pair (i : ℕ) (a b z : A) :=
  Similarity i (w.v a) (w.v b) (w.v z) ∨
    i = d.n+1 ∧ w.v a = d.u ∧ w.v b = d.u ∧ w.f a ≠ w.f b ∧ w.v z = d.t

private theorem sim (i : ℕ) (a b z : A) : letI := w.model; Similarity i a b z ↔ w.Pair i a b z := by
  let _ := w.model
  unfold Similarity
  rw [w.rel, mem_unmarkedSymbols]
  have pe : similaritySymbol i = similaritySymbol (d.n+1) ↔ i = d.n+1 := by
    refine ⟨fun eq => ?_, fun eq => eq ▸ rfl⟩
    have h := congrArg (fun r => r.val.1) eq
    cases i <;> exact Nat.succ.inj h
  rw [map_three, Data.adjust, pe]
  refine and_iff_right_of_imp ?_
  intro ha
  have le : i < d.k := by
    change w.Pair i a b z at ha
    rcases ha with h | ⟨rfl, _⟩
    · exact (w.bound (d.laws.nodes.similarity_typed _ _ _ _ h).1).trans_lt d.high
    · exact d.high
  cases i <;> exact ⟨le, by intro eq; cases eq⟩

private theorem low {i : ℕ} {a b : A} {z : M} (s : Similarity i (w.v a) (w.v b) z) :
    i ≤ d.n := by
  obtain ⟨ha,hb,ne,_⟩ := d.laws.nodes.similarity_typed _ _ _ _ s
  have := w.bound ha
  by_contra h
  have eq : i = d.n+1 := by omega
  subst i
  exact ne ((d.top (w.node_mem ha) ha).trans (d.top (w.node_mem hb) hb).symm)

private theorem order : letI := w.model; FiniteOrderLaws d.k A := by
  let _ := w.model
  have sort (s : SortTag) (a : A) : InSort s a → InSort s (w.v a) := by
    cases s with
    | order => exact (w.ord a).mp
    | nodes i => exact (w.node i a).mp
    | vertices i => exact fun h => (w.vertex i a h).elim
  have o := d.laws.order
  constructor
  · exact fun s t ne a h g => o.disjoint s t ne _ (sort _ _ h) (sort _ _ g)
  · intro a b h
    obtain ⟨ha,hb⟩ := o.typed _ _ ((w.below _ _).mp h)
    exact ⟨(w.ord _).mpr ha, (w.ord _).mpr hb⟩
  · exact fun a h => o.irrefl _ ((w.below _ _).mp h)
  · simp only [w.below]
    exact fun _ _ _ => o.trans _ _ _
  · simp only [w.ord,w.below]
    intro a b ha hb
    exact (o.linear _ _ ha hb).imp_left (w.eq_of_order ha)
  · simp only [w.threshold,w.ord]
    exact fun i a h => o.threshold_mem _ _ h.2
  · intro i hi
    obtain ⟨a,ha⟩ := w.onto (o.value i) (.inl (.inl ⟨i,hi,o.threshold_value i⟩))
    refine ⟨a, (w.threshold _ _).mpr ⟨hi,(o.threshold_iff _ _).mpr ha⟩, ?_⟩
    intro b hb
    have ht := ((w.threshold _ _).mp hb).2
    exact w.eq_of_order (o.threshold_mem _ _ ht) (((o.threshold_iff _ _).mp ht).trans ha.symm)
  · simp only [w.threshold,w.below]
    exact fun i _ _ _ p q => o.increasing _ _ _ p.2 q.2

private theorem pair_typed {i : ℕ} {a b z : A} (h : w.Pair i a b z) :
    Node i (w.v a) ∧ Node i (w.v b) ∧ a ≠ b ∧ InOrder (w.v z) := by
  rcases h with h | ⟨rfl,ha,hb,ne,ht⟩
  · obtain ⟨na,nb,n,o⟩ := d.laws.nodes.similarity_typed _ _ _ _ h
    exact ⟨na,nb,fun e => n (congrArg w.v e),o⟩
  · rw [ha,hb,ht]
    exact ⟨d.node_u,d.node_u,fun e => ne (congrArg w.f e),d.laws.order.threshold_mem _ _ d.th⟩

private theorem pair_unique {i : ℕ} {a b z r : A} (h : w.Pair i a b z) (g : w.Pair i a b r) :
    z = r := by
  obtain ⟨na,nb,_,o⟩ := w.pair_typed h
  apply w.eq_of_order o
  rcases h with h | ⟨_,ha,hb,_,hz⟩ <;> rcases g with g | ⟨_,ha',hb',_,hr⟩
  · exact (d.laws.nodes.similarity _ _ _ na nb
      (d.laws.nodes.similarity_typed _ _ _ _ h).2.2.1).unique h g
  · exact ((d.laws.nodes.similarity_typed _ _ _ _ h).2.2.1 (ha'.trans hb'.symm)).elim
  · exact ((d.laws.nodes.similarity_typed _ _ _ _ g).2.2.1 (ha.trans hb.symm)).elim
  · exact hz.trans hr.symm

private theorem pair_exists (i : ℕ) (a b : A) (na : Node i (w.v a)) (nb : Node i (w.v b)) (ne : a ≠ b) :
    ∃! z, w.Pair i a b z := by
  suffices p : ∃ z, w.Pair i a b z by
    obtain ⟨z,h⟩ := p
    exact ⟨z,h,fun _ g => w.pair_unique g h⟩
  by_cases e : w.v a = w.v b
  · have nf : w.f a ≠ w.f b := fun g => ne (w.inj _ _ e g)
    have ha : w.v a = d.u := by
      by_cases f : w.f a
      · exact w.fresh _ f
      · exact e.trans (w.fresh _ (by by_contra g; exact nf (propext (iff_of_false f g))))
    obtain ⟨z,hz⟩ := w.onto d.t (.inl (.inl ⟨_,le_rfl,d.th⟩))
    rw [ha] at na
    exact ⟨z,.inr ⟨d.index na d.node_u,ha,e.symm.trans ha,nf,hz⟩⟩
  · obtain ⟨r,hr⟩ := (d.laws.nodes.similarity _ _ _ na nb e).exists
    obtain ⟨z,hz⟩ := w.onto r (.inl (.inr (.inl
      ⟨i,(w.bound na).trans_lt d.high,_,w.node_mem na,_,w.node_mem nb,hr⟩)))
    exact ⟨z,.inl (hz.symm ▸ hr)⟩

private theorem old_pair {i : ℕ} {a b z : A} (h : w.Pair i a b z) (ne : i ≠ d.n+1) :
    Similarity i (w.v a) (w.v b) (w.v z) :=
  h.resolve_right fun g => ne g.1

private theorem top_pair {a b z : A} (h : w.Pair (d.n+1) a b z) : w.v z = d.t := by
  rcases h with h | h
  · have := w.low h
    omega
  · exact h.2.2.2.2

private theorem top_parent {a p : A} (na : Node (d.n+1) (w.v a)) :
    letI := w.model
    Parent d.n a p → w.v p = d.x ∨ w.v p = d.c := by
  let _ := w.model
  rw [w.parent]
  rintro (⟨_,_,e⟩ | ⟨_,h⟩)
  · exact .inl e
  · rw [d.top (w.node_mem na) na] at h
    exact .inr ((d.laws.nodes.parent _ _ d.node_u).unique h d.par)

/-- At the new pair the parent similarity is s, and t ≤ s by the
hypothesis of the child clause. Every lower pair uses the old inequality. -/
private theorem monotone (i : ℕ) (a b p q z r : A) :
    letI := w.model
    Parent i a p → Parent i b q → w.Pair (i+1) a b z → w.Pair i p q r →
      ¬ Below (w.v r) (w.v z) := by
  let _ := w.model
  intro pa pb h g
  obtain ⟨na,nb,_,_⟩ := w.pair_typed h
  have gi := w.old_pair g (by have := w.bound na; omega)
  by_cases e : i = d.n
  · subst i
    rw [w.top_pair h]
    have eq : w.v r = d.s := by
      obtain ⟨np,nq,ne,_⟩ := d.laws.nodes.similarity_typed _ _ _ _ gi
      apply (d.laws.nodes.similarity _ _ _ np nq ne).unique gi
      rcases w.top_parent na pa with hp | hp <;>
        rcases w.top_parent nb pb with hq | hq <;> rw [hp,hq] at ne ⊢
      · exact (ne rfl).elim
      · exact d.laws.nodes.symm _ _ _ _ d.sim
      · exact d.sim
      · exact (ne rfl).elim
    rw [eq]
    intro lt
    rcases d.le with e | hle
    · rw [e] at lt
      exact d.laws.order.irrefl _ lt
    · exact d.laws.order.irrefl _ (d.laws.order.trans _ _ _ lt hle)
  · rw [w.parent] at pa pb
    exact d.laws.nodes.monotone _ _ _ _ _ _ _
      (pa.resolve_left fun g => e g.2.1).2 (pb.resolve_left fun g => e g.2.1).2
      (w.old_pair h (by omega)) gi

private theorem parents (i : ℕ) (a : A) (na : Node (i+1) (w.v a)) :
    letI := w.model; ∃! b, Parent i a b := by
  let _ := w.model
  simp only [w.parent]
  by_cases f : w.f a
  · simp only [f, true_and, not_true_eq_false, false_and, or_false]
    rw [w.fresh _ f] at na
    obtain ⟨b,hb⟩ := w.onto d.x (.inr d.x_mem)
    exact ⟨b, ⟨Nat.succ.inj (d.index na d.node_u), hb⟩, fun c hc =>
      w.eq_of_lower (hc.2.symm ▸ d.node_x) le_rfl (hc.2.trans hb.symm)⟩
  · simp only [f, false_and, not_false_eq_true, true_and, false_or]
    obtain ⟨p,hp⟩ := (d.laws.nodes.parent _ _ na).exists
    obtain ⟨b,hb⟩ := w.onto p (.inr (nodes_parent d.laws (w.node_mem na) hp))
    have inherited : Parent i (w.v a) (w.v b) := hb.symm ▸ hp
    refine ⟨b, inherited, fun c hc => ?_⟩
    exact w.eq_of_lower (d.laws.nodes.parent_typed _ _ _ hc).2
      (Nat.le_of_succ_le_succ (w.bound na)) (((d.laws.nodes.parent _ _ na).unique hc hp).trans hb.symm)

private theorem nodes : letI := w.model; NodeLaws A := by
  let _ := w.model
  constructor
  · intro i a b
    rw [w.parent,w.node,w.node]
    rintro (⟨f,rfl,e⟩ | ⟨_,p⟩)
    · rw [w.fresh _ f,e]
      exact ⟨d.node_u,d.node_x⟩
    · exact d.laws.nodes.parent_typed _ _ _ p
  · intro i a na
    exact w.parents _ _ ((w.node _ _).mp na)
  · simp only [w.sim,w.node,w.ord]
    exact fun _ _ _ _ h => w.pair_typed h
  · simp only [w.sim,w.node]
    exact w.pair_exists
  · simp only [w.sim]
    rintro i a b z (h | ⟨e,ha,hb,ne,hz⟩)
    · exact .inl (d.laws.nodes.symm _ _ _ _ h)
    · exact .inr ⟨e,hb,ha,ne.symm,hz⟩
  · simp only [w.sim,w.threshold,w.below]
    rintro i a b z r (h | ⟨_,_,_,_,hz⟩) hr
    · exact d.laws.nodes.floor _ _ _ _ _ h hr.2
    · rw [hz, (d.laws.order.threshold_iff _ _).mp d.th,
        (d.laws.order.threshold_iff _ _).mp hr.2, d.laws.order.value_lt_iff]
      exact Nat.not_lt_zero _
  · simp only [w.sim,w.below]
    intro i a b c u v z h g l
    by_cases e : i = d.n+1
    · subst i
      rw [w.top_pair h,w.top_pair l]
      exact fun k => d.laws.order.irrefl _ k.1
    · exact d.laws.nodes.ultrametric _ _ _ _ _ _ _ (w.old_pair h e) (w.old_pair g e)
        (w.old_pair l e)
  · simp only [w.sim,w.below]
    exact w.monotone

private theorem weight (i : ℕ) (a b z : A) : letI := w.model; ¬ Weight i a b z := by
  let _ := w.model
  unfold Weight
  rw [w.rel, d.unchanged _ _ _ (by cases i <;> intro e <;> cases e)
    (by cases i <;> intro e <;> cases e)]
  rw [map_three]
  exact fun h => w.notVertex i a (d.laws.weights.typed i _ _ _ h.2).1

private theorem weights : letI := w.model; WeightLaws A := by
  let _ := w.model
  constructor
  · exact fun i a _ h => (w.vertex i a h).elim
  · exact fun i a b z h => (w.weight i a b z h).elim
  · exact fun i a b z h => (w.weight i a b z h).elim
  · exact fun i a b z _ h => (w.weight i a b z h).elim
  · exact fun i a b z h => (w.weight i a b z h).elim

private def first (i : ℕ) [NeZero i] : Fin (width i) :=
  ⟨0, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.factorial_pos _)⟩

private theorem row (i : ℕ) [NeZero i] (a : Fin i → Fin (width i) → A) (z r : A) :
    letI := w.model; ¬ Row i a z r := by
  let _ := w.model
  unfold Row
  rw [w.rel, d.unchanged _ _ _ (by
    cases i with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i => cases i <;> intro e <;> cases e) (by
    cases i with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i => cases i <;> intro e <;> cases e)]
  intro h
  have hr := (realize_matchesRow a z r w.v).mp h.2
  exact w.notVertex _ _ ((d.laws.typing i _ _ _ hr).vertex 0 (first i))

private theorem noMap (i : ℕ) [NeZero i] (z : A) (a : Fin (width i) → A)
    (y : Fin (width (i+1)) → A) : letI := w.model; ¬ transfer i z a y := by
  let _ := w.model
  unfold transfer
  rw [w.rel, d.unchanged _ _ _ (by
    cases i with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i => intro e; cases e) (by
    cases i with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i => intro e; cases e)]
  intro h
  have ht := (MapClause.realize_atom i w.v z a y).mp h.2
  obtain ⟨t,_,_,ha,_⟩ := (d.laws.maps i).typed _ _ _ ht
  exact w.notVertex _ _ (ha.2.1 (first i))

private theorem maps (i : ℕ) [NeZero i] : letI := w.model; MapLaws i A := by
  let _ := w.model
  constructor
  · exact fun z a b h => (w.noMap i z a b h).elim
  · exact fun z a b h => (w.noMap i z a b h).elim
  · exact fun z a b _ h => (w.noMap i z a b h).elim
  · exact fun _ a t h => (w.row i (fun _ => a) t t h.2.2).elim

/-- Even without vertices S3 tests the empty set. Its table is the
ambient admissible table, since no input list can be formed. -/
private theorem tables : letI := w.model; TableLaws admitted A := by
  let _ := w.model
  intro i m nz size x t ht light
  have no (j : Fin m) : False := w.vertex _ _ (light.1 j)
  have p := d.laws.tables i m size (w.v ∘ x) (w.v ∘ t)
    (fun j => ((w.threshold _ _).mp (ht j)).2)
    ⟨fun j => (no j).elim,fun j => (no j).elim⟩
  have eq : readTable x t = readTable (w.v ∘ x) (w.v ∘ t) := by
    funext a
    exact (no (a 0 (first i))).elim
  rw [eq]
  exact p

/-- Both diagrams satisfy the unmarked truncation, with the concrete S4 block laws. -/
theorem finiteLaws : letI := w.model; FiniteLaws d.k A MapBlockLaws := by
  let _ := w.model
  refine ⟨w.order, w.nodes, w.weights, ?_, w.tables, fun i _ _ => w.maps i, ?_, ?_⟩
  · exact fun i _ a z r h => (w.row i a z r h).elim
  · exact fun i _ _ z a _ b _ h => (w.noMap i z a b h.1).elim
  · exact fun i _ _ z _ _ a b _ _ h => (w.noMap i z (a 0) (b 0) (h 0).1).elim

end View

namespace Data

variable (d : Data M)

abbrev Root := ↥d.orderSet ⊕ ↥d.nodeSet
abbrev Full := d.Root ⊕ Unit

instance finiteOrder : Finite ↥d.orderSet := d.order_finite_set.to_subtype
instance finiteNodes : Finite ↥d.nodeSet := d.nodes_finite_set.to_subtype

def read : d.Root → M := Sum.elim Subtype.val Subtype.val

theorem read_inj : Function.Injective d.read := by
  have ne (a : d.orderSet) (b : d.nodeSet) : a.val ≠ b.val := by
    obtain ⟨i,_,nb⟩ := nodes_typed b.property
    intro e
    rw [← e] at nb
    exact d.laws.order.disjoint .order (.nodes _) (by simp) _
      (orderValues_typed d.laws a.property) nb
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (ne a b h).elim
  · exact (ne b a h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext h)

def rootView : View d d.Root where
  v := d.read
  f _ := False
  mem := by rintro (a|a); exact .inl a.property; exact .inr a.property
  onto := by
    rintro y (hy|hy)
    · exact ⟨.inl ⟨y,hy⟩,rfl⟩
    · exact ⟨.inr ⟨y,hy⟩,rfl⟩
  inj _ _ e _ := d.read_inj e
  fresh _ h := h.elim

def fullView : View d d.Full where
  v := Sum.elim d.read (fun _ => d.u)
  f := Sum.elim (fun _ => False) (fun _ => True)
  mem := by
    rintro (a|_)
    · exact d.rootView.mem a
    · exact .inr d.u_mem
  onto := by
    intro y hy
    obtain ⟨a,ha⟩ := d.rootView.onto _ hy
    exact ⟨.inl a,ha⟩
  inj := by
    rintro (a|a) (b|b) e f
    · exact congrArg Sum.inl (d.read_inj e)
    · exact (false_ne_true f).elim
    · exact (false_ne_true f.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  fresh := by
    rintro (a|a) h
    · exact False.elim h
    · rfl

noncomputable def level (a : d.nodeSet) : ℕ := (nodes_typed a.property).choose

private theorem atLevel (a : d.nodeSet) : Node (d.level a) a.val :=
  (nodes_typed a.property).choose_spec.2

/-- All constants and similarities of the old chains are already in the
root. The only new similarity value is t, itself one of the constants. -/
noncomputable def request : ExtensionRequest ↥d.orderSet ↥d.orderSet ↥d.nodeSet where
  old := Function.Embedding.refl _
  height := d.k
  named i := ⟨d.laws.order.value i.val,
    .inl ⟨_, Nat.le_of_lt_succ i.isLt, d.laws.order.threshold_value _⟩⟩
  lt a b := Below a.val b.val
  sort := Sum.elim (fun a => .nodes (d.level a)) (fun _ => .nodes (d.n+1))
  nonorder := by rintro (a|a) <;> simp
  full := d.diagram d.fullView.v d.fullView.f

private theorem root_eq : d.request.root = d.diagram d.rootView.v d.rootView.f := by
  have e : (fun z : d.Root => Sum.inl (Sum.map d.request.old id z) : d.Root → d.Full) =
      Sum.inl := by
    funext z
    cases z <;> rfl
  unfold ExtensionRequest.root
  rw [e]
  rfl

theorem ordered : d.request.Ordered (Subtype.val : d.orderSet → M) := by
  refine ⟨Subtype.val_injective, fun i => orderValues_typed d.laws i.property,
    fun _ _ => Iff.rfl, ?_⟩
  intro i a
  rw [d.laws.order.threshold_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem root_matches : d.request.root.Matches d.read := by
  rw [d.root_eq]
  refine ⟨d.read_inj, fun r a => ?_⟩
  exact (d.old _ r.val.2 (d.read ∘ a)).symm

/-- The same proof of the finite laws applies before and after adding
the fresh position. No extension axiom is used to establish legality. -/
theorem legal : d.request.Legal MapBlockLaws := by
  refine ⟨Nat.zero_lt_of_lt d.high, rfl, ?_, ?_, d.fullView.finiteLaws, ?_⟩
  · refine ⟨fun _ _ e => Sum.inl.inj (Sum.inl.inj e), ?_, ?_, ?_⟩
    · exact fun a => (d.fullView.ord _).mpr (d.ordered.2.1 a)
    · exact fun a b => d.fullView.below _ _
    · intro i a
      exact (d.fullView.threshold i.val (ExtensionRequest.orderPos a)).trans
        ((and_iff_right (show i.val ≤ d.k from Nat.le_of_lt_succ i.isLt)).trans
          (d.ordered.2.2.2 i a))
  · rintro (a|a)
    · exact (d.fullView.node (d.level a) _).mpr (d.atLevel a)
    · exact (d.fullView.node (d.n+1) _).mpr d.node_u
  · rw [d.root_eq]
    exact d.rootView.finiteLaws

private theorem transport {D : Diagram A} {v : A → M} (h : D.Matches v)
    {l : ℕ} {r : lang.Relations l} {a : Fin l → A} (p : D.model.RelMap r a) :
    RelMap r (v ∘ a) := by
  obtain ⟨hr,ha⟩ := p
  exact (h.2 ⟨⟨l,r⟩,hr⟩ a).mpr ha

/-- The witness is fresh over both ancestor chains. -/
theorem child (holds : d.request.Holds M) :
    ∃ y : M, Parent d.n y d.x ∧ Similarity (d.n+1) d.u y d.t ∧ y ∉ d.nodeSet := by
  obtain ⟨y,_,hm⟩ := holds Subtype.val Subtype.val d.ordered d.atLevel d.root_matches
  let a : d.Full := .inl (.inr ⟨d.u,d.u_mem⟩)
  let b : d.Full := .inl (.inr ⟨d.x,d.x_mem⟩)
  let z : d.Full := .inl (.inl ⟨d.t,.inl ⟨_,le_rfl,d.th⟩⟩)
  let c : d.Full := .inr ()
  let v : d.Full → M := Sum.elim d.read (fun _ => y)
  change d.request.full.Matches v at hm
  have p := (d.fullView.parent d.n c b).mpr (.inl ⟨trivial,rfl,rfl⟩)
  have s := (d.fullView.sim (d.n+1) a c z).mpr
    (.inr ⟨rfl,rfl,rfl,false_ne_true,rfl⟩)
  refine ⟨y, ?_, ?_, ?_⟩
  · have h := transport hm (r := parentSymbol d.n) (a := ![c,b]) p
    rw [map_two] at h
    exact h
  · have h := transport hm (r := similaritySymbol (d.n+1)) (a := ![a,c,z]) s
    rw [map_three] at h
    exact h
  · intro hy
    have ne : c ≠ (.inl (.inr ⟨y,hy⟩) : d.Full) := by simp [c]
    exact ne (hm.1 rfl)

end Data

end Children

variable {M : Type} [lang.Structure M]

/-- A single unmarked S5 extension supplies the child needed to lift a
member of a projected ball. The threshold and all order values are fixed. -/
theorem LocalLaws.childSupply_of_s5 (laws : LocalLaws M)
    (s5 : M ⊨ legalExtensionTheory MapBlockLaws) : ChildSupply M := by
  intro n k hk c x u s t p sim ht le
  let d : Children.Data M := ⟨laws,n,k,hk,c,x,u,s,t,p,sim,ht,le⟩
  have holds := (model_legalExtension_iff MapBlockLaws M).mp s5 _ _ _ d.request d.legal
  obtain ⟨y,py,sy,_⟩ := d.child holds
  exact ⟨y,py,sy⟩

/-- Full models supply lifts at each prescribed higher threshold. -/
theorem Laws.childSupply (laws : Laws M) : ChildSupply M :=
  laws.toLocalLaws.childSupply_of_s5 ((model_legalExtension_iff _ _).mpr laws.extend)

theorem childSupply_of_model (h : M ⊨ theory) : ChildSupply M :=
  ((model_iff M).mp h).childSupply

theorem model_childSupplyTheory (h : M ⊨ theory) : M ⊨ childSupplyTheory :=
  (model_childSupply_iff M).mpr (childSupply_of_model h)

end VCSimpler.FO.Auxiliary
