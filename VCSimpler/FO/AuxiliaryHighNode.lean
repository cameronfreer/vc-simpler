module

public import VCSimpler.FO.AuxiliaryNear

/-! # Adjoining a node to a finite unmarked diagram

The old diagram consists of nodes and order points. The new node has
one prescribed parent when above level one. All its similarities to
the old top level are given, including their order positions.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.HighNode

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- Data in the old diagram. The value of p is immaterial at level one. -/
structure Request (M ι : Type) [lang.Structure M] where
  n : ℕ
  src : FiniteLaws (n+1) M MapBlockLaws
  retained : ∀ x : M, Retained (n+1) x
  noVertex : ∀ i (x : M), ¬ Vertex i x
  p : M
  parent : ∀ j, n = j+1 → Node j p
  v : ι → M
  inj : Function.Injective v
  node : ∀ a, Node n (v a)
  top : ∀ x : M, Node n x → ∃ a, v a = x
  d : ι → M
  ord : ∀ a, InOrder (d a)
  floor : ∀ a t, Threshold 0 t → ¬ Below (d a) t
  bound : ∀ a j, n = j+1 → ∀ q t, Parent j (v a) q → Similarity j p q t →
    ¬ Below t (d a)
  triple : ∀ a b t, Similarity n (v a) (v b) t → SimilarityTriple (d a) (d b) t

namespace Request

variable {M ι : Type} [lang.Structure M] (r : Request M ι)

def pair (i : ℕ) (x t : M) := r.n = i ∧ ∃ a, r.v a = x ∧ r.d a = t

def extra : (k : ℕ) → lang.Relations k → (Fin k → Option M) → Prop
  | 1, s, a => match a 0 with
    | none => s = (SortTag.nodes (s.val.1 - 1)).symbol ∧ r.n = s.val.1 - 1
    | _ => False
  | 2, s, a => match a 0, a 1 with
    | none, some y => s = parentSymbol (s.val.1 - 2) ∧ r.n = s.val.1 - 2 + 1 ∧ y = r.p
    | _, _ => False
  | 3, s, a => match a 0, a 1, a 2 with
    | none, some y, some t | some y, none, some t =>
      s = similaritySymbol (s.val.1 - 1) ∧ r.pair (s.val.1 - 1) y t
    | _, _, _ => False
  | _, _, _ => False

/-- Only node, parent and similarity relations acquire new tuples. -/
@[instance_reducible] def model : lang.Structure (Option M) where
  RelMap {k} s a :=
    ((∀ j, (a j).isSome) ∧ RelMap s ((fun x : Option M => x.getD r.p) ∘ a)) ∨ r.extra k s a

theorem old {k : ℕ} (s : lang.Relations k) (a : Fin k → M) :
    letI := r.model
    RelMap s (some ∘ a) ↔ RelMap s a := by
  change ((∀ _ : Fin k, true = true) ∧ RelMap s a ∨ r.extra k s (some ∘ a)) ↔ _
  have no : ¬ r.extra k s (some ∘ a) := by
    match k with
    | 0 | 1 | 2 | 3 | _+4 => exact id
  simp [no]

private theorem fresh {k : ℕ} (s : lang.Relations k) (a : Fin k → Option M)
    (i : Fin k) (hi : a i = none) :
    letI := r.model
    RelMap s a ↔ r.extra k s a := by
  refine or_iff_right ?_
  intro h
  have t := h.1 i
  simp [hi] at t

private theorem one (s : lang.Relations 1) (x : M) :
    letI := r.model
    RelMap s ![some x] ↔ RelMap s ![x] := by
  rw [show ![some x] = some ∘ ![x] by funext i; fin_cases i; rfl]
  exact r.old _ _

private theorem two (s : lang.Relations 2) (x y : M) :
    letI := r.model
    RelMap s ![some x, some y] ↔ RelMap s ![x,y] := by
  rw [show ![some x,some y] = some ∘ ![x,y] by funext i; fin_cases i <;> rfl]
  exact r.old _ _

private theorem three (s : lang.Relations 3) (x y t : M) :
    letI := r.model
    RelMap s ![some x, some y, some t] ↔ RelMap s ![x,y,t] := by
  rw [show ![some x,some y,some t] = some ∘ ![x,y,t] by funext i; fin_cases i <;> rfl]
  exact r.old _ _

def level (i : ℕ) : Option M → Prop
  | none => r.n = i
  | some x => Node i x

def edge (i : ℕ) : Option M → Option M → Prop
  | some x, some y => Parent i x y
  | none, some y => r.n = i+1 ∧ y = r.p
  | _, none => False

def sim (i : ℕ) : Option M → Option M → M → Prop
  | some x, some y, t => Similarity i x y t
  | none, some x, t | some x, none, t => r.pair i x t
  | none, none, _ => False

theorem node_iff (i : ℕ) (x : Option M) : letI := r.model; Node i x ↔ r.level i x := by
  cases x with
  | some x => exact r.one _ x
  | none =>
    unfold Node InSort
    rw [r.fresh _ _ 0 rfl]
    cases i <;> exact and_iff_right rfl

theorem parent_iff (i : ℕ) (x y : Option M) : letI := r.model; Parent i x y ↔ r.edge i x y := by
  unfold Parent
  cases x <;> cases y
  · exact r.fresh _ _ 0 rfl
  · rw [r.fresh _ _ 0 rfl]
    exact and_iff_right rfl
  · exact r.fresh _ _ 1 rfl
  · exact r.two _ _ _

theorem sim_iff (i : ℕ) (x y t : Option M) :
    letI := r.model
    Similarity i x y t ↔ ∃ u, t = some u ∧ r.sim i x y u := by
  unfold Similarity
  cases t with
  | none =>
    rw [r.fresh _ _ 2 rfl]
    simp only [reduceCtorEq, false_and, exists_false]
    cases x <;> cases y <;> rfl
  | some t =>
    simp only [Option.some.injEq, exists_eq_left']
    cases x <;> cases y
    · exact r.fresh _ _ 0 rfl
    · rw [r.fresh _ _ 0 rfl]
      cases i <;> exact and_iff_right rfl
    · rw [r.fresh _ _ 1 rfl]
      cases i <;> exact and_iff_right rfl
    · exact r.three _ _ _ _

theorem fresh_sort (s : SortTag) :
    letI := r.model
    InSort s (none : Option M) ↔ s = .nodes r.n := by
  let _ := r.model
  cases s with
  | nodes i =>
    change Node i _ ↔ _
    rw [r.node_iff]
    exact ⟨fun e => congrArg SortTag.nodes (Eq.symm e), fun e => (SortTag.nodes.inj e).symm⟩
  | order =>
    unfold InSort
    rw [r.fresh _ _ 0 rfl]
    exact iff_of_false (fun h => by cases congrArg Subtype.val h.1) (by simp)
  | vertices i =>
    unfold InSort
    rw [r.fresh _ _ 0 rfl]
    refine iff_of_false ?_ (by simp)
    intro h
    cases i <;> cases congrArg Subtype.val h.1

theorem threshold_iff (i : ℕ) (x : Option M) :
    letI := r.model
    Threshold i x ↔ ∃ t, x = some t ∧ Threshold i t := by
  cases x with
  | some x =>
    simp only [Option.some.injEq, exists_eq_left']
    exact r.one _ _
  | none =>
    unfold Threshold
    rw [r.fresh _ _ 0 rfl]
    simp only [reduceCtorEq, false_and, exists_false]
    apply iff_false_intro
    intro h
    match i with
    | 0 | 1 | _+2 => cases congrArg Subtype.val h.1

private theorem lt_iff (x y : Option M) :
    letI := r.model
    Below x y ↔ ∃ a b, x = some a ∧ y = some b ∧ Below a b := by
  unfold Below
  cases x <;> cases y <;> simp only [reduceCtorEq, Option.some.injEq, false_and,
    and_false, exists_false, exists_eq_left', exists_and_left]
  · exact r.fresh _ _ 0 rfl
  · rw [r.fresh _ _ 0 rfl]
    exact iff_false_intro (fun h => by cases congrArg Subtype.val h.1)
  · exact r.fresh _ _ 1 rfl
  · exact r.two _ _ _

private theorem ord_old (x : M) : letI := r.model; InOrder (some x) ↔ InOrder x :=
  r.one _ _

private theorem below_old (x y : M) : letI := r.model; Below (some x) (some y) ↔ Below x y :=
  r.two _ _ _

theorem nonorder : letI := r.model; ¬ InOrder (none : Option M) :=
  fun h => by cases (r.fresh_sort .order).mp h

private theorem order : letI := r.model; FiniteOrderLaws (r.n+1) (Option M) := by
  let _ := r.model
  have O := r.src.order
  constructor
  · rintro s t ne (_ | x) hs ht
    · exact ne (((r.fresh_sort s).mp hs).trans ((r.fresh_sort t).mp ht).symm)
    · exact O.disjoint s t ne x ((r.one s.symbol x).mp hs) ((r.one t.symbol x).mp ht)
  · intro x y h
    obtain ⟨a,b,rfl,rfl,lt⟩ := (r.lt_iff x y).mp h
    rw [r.ord_old, r.ord_old]
    exact O.typed _ _ lt
  · intro x h
    obtain ⟨a,b,rfl,e,lt⟩ := (r.lt_iff x x).mp h
    obtain rfl := Option.some.inj e
    exact O.irrefl _ lt
  · intro x y z h k
    obtain ⟨a,b,rfl,rfl,lt⟩ := (r.lt_iff x y).mp h
    obtain ⟨c,d,e,rfl,gt⟩ := (r.lt_iff _ z).mp k
    obtain rfl := Option.some.inj e
    exact (r.below_old _ _).mpr (O.trans _ _ _ lt gt)
  · rintro (_ | x) (_ | y) hx hy
    · exact (r.nonorder hx).elim
    · exact (r.nonorder hx).elim
    · exact (r.nonorder hy).elim
    · rw [Option.some.injEq, r.below_old, r.below_old]
      exact O.linear _ _ ((r.ord_old _).mp hx) ((r.ord_old _).mp hy)
  · intro i x ht
    obtain ⟨a,rfl,h⟩ := (r.threshold_iff _ _).mp ht
    exact (r.ord_old _).mpr (O.threshold_mem _ _ h)
  · intro i hi
    obtain ⟨a,ha,u⟩ := O.singleton i hi
    refine ⟨some a, (r.threshold_iff _ _).mpr ⟨_,rfl,ha⟩, ?_⟩
    intro y hy
    obtain ⟨b,rfl,hb⟩ := (r.threshold_iff _ _).mp hy
    exact congrArg some (u b hb)
  · intro i hi x y hx hy
    obtain ⟨a,rfl,ha⟩ := (r.threshold_iff _ _).mp hx
    obtain ⟨b,rfl,hb⟩ := (r.threshold_iff _ _).mp hy
    exact (r.below_old _ _).mpr (O.increasing _ hi _ _ ha hb)

private theorem pair_exists {i : ℕ} {x : M} (hi : r.n = i) (hx : Node i x) :
    ∃! t, r.pair i x t := by
  subst i
  obtain ⟨a,rfl⟩ := r.top x hx
  refine ⟨r.d a, ⟨rfl, a, rfl, rfl⟩, ?_⟩
  rintro t ⟨_,b,h,rfl⟩
  exact congrArg r.d (r.inj h)

private theorem sim_exists {i : ℕ} {x y : Option M} (hx : r.level i x) (hy : r.level i y)
    (ne : x ≠ y) : ∃! t, r.sim i x y t := by
  cases x <;> cases y
  · exact (ne rfl).elim
  · exact r.pair_exists hx hy
  · exact r.pair_exists hy hx
  · exact r.src.nodes.similarity _ _ _ hx hy (fun h => ne (congrArg some h))

private theorem ultra {i : ℕ} {x y z : Option M} {a b c : M}
    (s : r.sim i x y a) (t : r.sim i y z b) (u : r.sim i x z c) :
    ¬ (Below c a ∧ Below c b) := by
  cases x <;> cases y <;> cases z <;> simp only [sim] at s t u
  · obtain ⟨e,j,rfl,rfl⟩ := s
    obtain ⟨_,k,rfl,rfl⟩ := u
    subst i
    exact (r.triple j k b t).2.1
  · obtain ⟨e,j,rfl,rfl⟩ := s
    obtain ⟨_,k,rfl,rfl⟩ := t
    subst i
    exact (r.triple j k c u).2.2
  · obtain ⟨e,j,rfl,rfl⟩ := t
    obtain ⟨_,k,rfl,rfl⟩ := u
    subst i
    exact fun h => (r.triple k j a s).1 h.symm
  · exact r.src.nodes.ultrametric _ _ _ _ _ _ _ s t u

private theorem mono {i : ℕ} {x y p q : Option M} {a b : M}
    (px : r.edge i x p) (py : r.edge i y q)
    (s : r.sim (i+1) x y a) (t : r.sim i p q b) : ¬ Below b a := by
  cases p <;> cases q <;> cases x <;> cases y <;>
    simp only [edge, sim] at px py s t
  · obtain ⟨e,rfl⟩ := px
    obtain ⟨_,j,rfl,rfl⟩ := s
    exact r.bound j i e _ _ py t
  · obtain ⟨e,rfl⟩ := py
    obtain ⟨_,j,rfl,rfl⟩ := s
    exact r.bound j i e _ _ px (r.src.nodes.symm _ _ _ _ t)
  · exact r.src.nodes.monotone _ _ _ _ _ _ _ px py s t

theorem nodes : letI := r.model; NodeLaws (Option M) := by
  let _ := r.model
  have N := r.src.nodes
  constructor
  · intro i x y e
    rw [r.parent_iff] at e
    rw [r.node_iff, r.node_iff]
    cases x <;> cases y <;> simp only [edge, level] at e ⊢
    · obtain ⟨h,rfl⟩ := e
      exact ⟨h, r.parent i h⟩
    · exact N.parent_typed _ _ _ e
  · intro i x hx
    rw [r.node_iff] at hx
    simp only [r.parent_iff]
    cases x with
    | none =>
      refine ⟨some r.p, ⟨hx, rfl⟩, ?_⟩
      rintro (_ | y) e
      · exact False.elim e
      · exact congrArg some e.2
    | some x =>
      obtain ⟨q,hq,u⟩ := N.parent i x hx
      refine ⟨some q, hq, ?_⟩
      rintro (_ | y) e
      · exact False.elim e
      · exact congrArg some (u y e)
  · intro i x y t h
    obtain ⟨u,rfl,s⟩ := (r.sim_iff _ _ _ _).mp h
    rw [r.node_iff, r.node_iff, r.ord_old]
    cases x <;> cases y <;> simp only [sim, level] at s ⊢
    · obtain ⟨e,a,rfl,rfl⟩ := s
      subst i
      exact ⟨rfl, r.node _, by simp, r.ord _⟩
    · obtain ⟨e,a,rfl,rfl⟩ := s
      subst i
      exact ⟨r.node _, rfl, by simp, r.ord _⟩
    · obtain ⟨nx,ny,ne,o⟩ := N.similarity_typed _ _ _ _ s
      exact ⟨nx,ny,fun h => ne (Option.some.inj h),o⟩
  · intro i x y hx hy ne
    obtain ⟨u,s,uniq⟩ := r.sim_exists ((r.node_iff _ _).mp hx) ((r.node_iff _ _).mp hy) ne
    refine ⟨some u, (r.sim_iff _ _ _ _).mpr ⟨u,rfl,s⟩, ?_⟩
    intro t ht
    obtain ⟨v,rfl,sv⟩ := (r.sim_iff _ _ _ _).mp ht
    exact congrArg some (uniq v sv)
  · intro i x y t h
    obtain ⟨u,rfl,s⟩ := (r.sim_iff _ _ _ _).mp h
    refine (r.sim_iff _ _ _ _).mpr ⟨u,rfl,?_⟩
    cases x <;> cases y
    · exact s
    · exact s
    · exact s
    · exact N.symm _ _ _ _ s
  · intro i x y t z h hz
    obtain ⟨u,rfl,s⟩ := (r.sim_iff _ _ _ _).mp h
    obtain ⟨v,rfl,hv⟩ := (r.threshold_iff _ _).mp hz
    rw [r.below_old]
    cases x <;> cases y <;> simp only [sim] at s
    · obtain ⟨_,a,_,rfl⟩ := s
      exact r.floor a v hv
    · obtain ⟨_,a,_,rfl⟩ := s
      exact r.floor a v hv
    · exact N.floor _ _ _ _ _ s hv
  · intro i x y z a b c s t u
    obtain ⟨_,rfl,h⟩ := (r.sim_iff _ _ _ _).mp s
    obtain ⟨_,rfl,k⟩ := (r.sim_iff _ _ _ _).mp t
    obtain ⟨_,rfl,l⟩ := (r.sim_iff _ _ _ _).mp u
    rw [r.below_old, r.below_old]
    exact r.ultra h k l
  · intro i x y p q a b px py s t
    obtain ⟨_,rfl,h⟩ := (r.sim_iff _ _ _ _).mp s
    obtain ⟨_,rfl,k⟩ := (r.sim_iff _ _ _ _).mp t
    rw [r.below_old]
    exact r.mono ((r.parent_iff _ _ _).mp px) ((r.parent_iff _ _ _).mp py) h k

def read (x : Option M) := x.getD r.p

private theorem inherited {k : ℕ} {s : lang.Relations k} {a : Fin k → Option M}
    (size : 3 ≤ k) (ne : ∀ i, s.val ≠ (similaritySymbol i).val) :
    letI := r.model
    RelMap s a → RelMap s (r.read ∘ a) := by
  rintro (h | h)
  · exact h.2
  · match k with
    | 0 | 1 | 2 => omega
    | 3 =>
      simp only [extra] at h
      split at h
      · exact (ne _ (congrArg Subtype.val h.1)).elim
      · exact (ne _ (congrArg Subtype.val h.1)).elim
      · exact h.elim
    | _+4 => exact False.elim h

private theorem vertex (i : ℕ) (x : Option M) : letI := r.model; ¬ Vertex i x := by
  intro h
  cases x with
  | none => cases (r.fresh_sort _).mp h
  | some x => exact r.noVertex i x ((r.one _ _).mp h)

private theorem weight (i : ℕ) (x y t : Option M) : letI := r.model; ¬ Weight i x y t := by
  intro h
  have w := r.inherited (s := weightSymbol i) (a := ![x,y,t]) le_rfl (by
    intro j
    cases i <;> cases j <;> intro e <;> cases e) h
  rw [show r.read ∘ ![x,y,t] = ![r.read x, r.read y, r.read t] by
    funext j; fin_cases j <;> rfl] at w
  exact r.noVertex i _ (r.src.weights.typed i _ _ _ w).1

private theorem weights : letI := r.model; WeightLaws (Option M) := by
  let _ := r.model
  constructor
  · exact fun i a _ h => (r.vertex i a h).elim
  · exact fun i a b z h => (r.weight i a b z h).elim
  · exact fun i a b z h => (r.weight i a b z h).elim
  · exact fun i a b z _ h => (r.weight i a b z h).elim
  · exact fun i a b z h => (r.weight i a b z h).elim

private theorem pos (i : ℕ) [NeZero i] : 0 < width i :=
  Nat.mul_pos (NeZero.pos i) (Nat.factorial_pos _)

private def first (i : ℕ) [NeZero i] : Fin (width i) := ⟨0, pos i⟩

private theorem row (i : ℕ) [NeZero i] (a : Fin i → Fin (width i) → Option M)
    (z t : Option M) : letI := r.model; ¬ Row i a z t := by
  intro h
  unfold Row at h
  have sz : 3 ≤ i * width i + 2 := by
    have := Nat.mul_pos (NeZero.pos i) (pos i)
    omega
  have b := r.inherited sz (by
    intro j
    cases i with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i => cases i <;> cases j <;> intro e <;> cases e) h
  have old := (realize_matchesRow a z t r.read).mp b
  exact r.noVertex _ _ ((r.src.typing i _ _ _ old).vertex 0 (first i))

private theorem noMap (i : ℕ) [NeZero i] (hi : i < r.n+1)
    (z : Option M) (a : Fin (width i) → Option M) (y : Fin (width (i+1)) → Option M) :
    letI := r.model
    ¬ transfer i z a y := by
  intro h
  unfold transfer at h
  have sz : 3 ≤ 1 + width i + width (i+1) := by
    have := pos i
    have := pos (i+1)
    omega
  have b := r.inherited sz (by
    intro j
    cases i with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i => cases j <;> intro e <;> cases e) h
  have tr := (MapClause.realize_atom i r.read z a y).mp b
  obtain ⟨_,_,_,ha,_⟩ := (r.src.maps i hi).typed _ _ _ tr
  exact r.noVertex _ _ (ha.2.1 (first i))

private theorem maps (i : ℕ) [NeZero i] (hi : i < r.n+1) :
    letI := r.model
    MapLaws i (Option M) := by
  let _ := r.model
  constructor
  · exact fun z a b h => (r.noMap i hi z a b h).elim
  · exact fun z a b h => (r.noMap i hi z a b h).elim
  · exact fun z a b _ h => (r.noMap i hi z a b h).elim
  · exact fun _ a t h => (r.row i (fun _ => a) t t h.2.2).elim

private theorem tables : letI := r.model; TableLaws admitted (Option M) := by
  let _ := r.model
  intro i m nz size x t ht light
  have no (j : Fin m) : False := r.vertex _ _ (light.1 j)
  have old := r.src.tables i m size (r.read ∘ x) (r.read ∘ t) (by
    intro j
    obtain ⟨u, e, hu⟩ := (r.threshold_iff _ _).mp (ht j)
    rw [Function.comp_apply, e]
    exact hu) ⟨fun j => (no j).elim, fun j => (no j).elim⟩
  have eq : readTable x t = readTable (r.read ∘ x) (r.read ∘ t) := by
    funext a
    exact (no (a 0 (first i))).elim
  rw [eq]
  exact old

/-- The extension satisfies the actual finite laws including S3 and S4. -/
theorem finiteLaws : letI := r.model; FiniteLaws (r.n+1) (Option M) MapBlockLaws := by
  let _ := r.model
  refine ⟨r.order, r.nodes, r.weights, ?_, r.tables, fun i _ => r.maps i, ?_, ?_⟩
  · exact fun i _ a z t h => (r.row i a z t h).elim
  · exact fun i _ hi z a _ b _ h => (r.noMap i hi z a b h.1).elim
  · exact fun i _ hi z _ _ a b _ _ h => (r.noMap i hi z (a 0) (b 0) (h 0).1).elim

theorem all_retained : letI := r.model; ∀ x : Option M, Retained (r.n+1) x := by
  let _ := r.model
  rintro (_ | x)
  · exact .inr (.inl ⟨r.n, Nat.lt_succ_self _, (r.node_iff _ _).mpr rfl⟩)
  rcases r.retained x with o | ⟨j,hj,n⟩ | ⟨j,_,v⟩
  · exact .inl ((r.ord_old _).mpr o)
  · exact .inr (.inl ⟨j,hj,(r.node_iff _ _).mpr n⟩)
  · exact (r.noVertex j x v).elim

theorem closed : letI := r.model; ClosedThrough (r.n+1) (Set.range (some : M → Option M)) := by
  let _ := r.model
  constructor
  · rintro i _ _ ⟨x,rfl⟩ (_ | p) h
    · exact False.elim ((r.parent_iff _ _ _).mp h)
    · exact Set.mem_range_self p
  · exact fun i _ hi z _ a _ y t => (r.noMap i hi z a y t).elim
  · intro i _ t ht
    obtain ⟨u,rfl,_⟩ := (r.threshold_iff _ _).mp ht
    exact Set.mem_range_self u
  · intro i _ x _ y _ t s
    obtain ⟨u,rfl,_⟩ := (r.sim_iff _ _ _ _).mp s
    exact Set.mem_range_self u
  · exact fun i _ x _ y _ t h => (r.weight i x y t h).elim

/-- Apply S5 to the constructed extension. The old realization fixes
all the order points, so no extra order choices are needed. -/
theorem realize [Finite M] {N : Type} [lang.Structure N] (l : Laws N) (f : M → N)
    (m : (Restriction.diagram (r.n+1) (id : M → M)).Matches f) :
    ∃ w, Node r.n w ∧ ParentAt r.n w (f r.p) ∧
      ∀ a, Similarity r.n w (f (r.v a)) (f (r.d a)) := by
  let _ := r.model
  let P := Set.range (some : M → Option M)
  let Q := insert (none : Option M) P
  have full : Q = Set.univ := by
    ext x
    cases x <;> simp [Q, P]
  have all : ClosedThrough (r.n+1) Q := by
    rw [full]
    constructor <;> intros <;> first | exact Set.subset_univ _ | exact Set.mem_univ _
  have oldMatch : (Restriction.diagram (r.n+1) (some : M → Option M)).Matches f := by
    refine ⟨m.1, fun s a => ?_⟩
    exact (m.2 s a).trans (r.old s.val.2 a).symm
  obtain ⟨u,mu,eq⟩ := Restriction.reindex_match (Option.some_injective M) oldMatch
    (g := (Subtype.val : P → Option M)) Subtype.val_injective (by rw [Subtype.range_val])
  obtain ⟨g,mg,keep⟩ := l.extend_insert (Nat.succ_pos _) r.finiteLaws
    (Set.finite_range (some : M → Option M)) r.closed all (fun x _ => r.all_retained x)
    (by simp) r.nonorder mu
  let z : Q := ⟨none, .inl rfl⟩
  let inc (x : M) : Q := ⟨some x, .inr (Set.mem_range_self x)⟩
  have fix (x : M) : g (inc x) = f x :=
    (keep ⟨some x, Set.mem_range_self x⟩).trans (eq _ x rfl)
  have same := Restriction.eq_diagram rfl mg
  have s (a : ι) : Similarity r.n (g z) (f (r.v a)) (f (r.d a)) := by
    rw [← fix, ← fix]
    have st : Similarity r.n (none : Option M) (some (r.v a)) (some (r.d a)) :=
      (r.sim_iff _ _ _ _).mpr ⟨_, rfl, rfl, a, rfl, rfl⟩
    have h := (Restriction.similarity_iff (r.n+1) (Subtype.val : Q → Option M)
      r.n z (inc (r.v a)) (inc (r.d a))).mpr ⟨Nat.lt_succ_self _, st⟩
    rw [same] at h
    exact ((Restriction.similarity_iff _ g _ _ _ _).mp h).2
  refine ⟨g z, ?_, ?_, s⟩
  · have h := (Restriction.node_iff (r.n+1) (Subtype.val : Q → Option M) r.n z).mpr
      ⟨Nat.lt_succ_self _, (r.node_iff _ _).mpr rfl⟩
    rw [same] at h
    exact ((Restriction.node_iff _ g _ _).mp h).2
  · intro j hj
    rw [← fix]
    have h := (Restriction.parent_iff (r.n+1) (Subtype.val : Q → Option M) j z (inc r.p)).mpr
      ⟨by omega, (r.parent_iff _ _ _).mpr ⟨hj,rfl⟩⟩
    rw [same] at h
    exact ((Restriction.parent_iff _ g _ _ _).mp h).2

end Request

end VCSimpler.FO.Auxiliary.HighNode
