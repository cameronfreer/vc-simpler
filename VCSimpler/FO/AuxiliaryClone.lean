module

public import VCSimpler.FO.AuxiliaryProjection
public import VCSimpler.FO.AuxiliaryObstruction

/-! # Copying a finite path at an order cut

The extension adds exactly one node at each level through h. Similarities to
old nodes are truncated at d, including the value d at the original center.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Clone

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {M : Type*} [lang.Structure M] {i h : ℕ} {c x y d u v w : M}

/-- The fragment needed on a finite diagram. No density or infinite
sequence of thresholds is assumed. -/
structure CutOrder (M : Type*) [lang.Structure M] : Prop where
  typed : ∀ x y : M, Below x y → InOrder x ∧ InOrder y
  irrefl : ∀ x : M, ¬ Below x x
  trans : ∀ x y z : M, Below x y → Below y z → Below x z
  linear : ∀ x y : M, InOrder x → InOrder y → x = y ∨ Below x y ∨ Below y x

theorem CutOrder.ofOrderLaws (O : OrderLaws M) : CutOrder M :=
  ⟨O.typed, O.irrefl, O.trans, O.linear⟩

/-- Graph of the minimum, treating the diagonal as infinity. -/
inductive Cut (i : ℕ) (c d : M) : M → M → Prop
  | center : Cut i c d c d
  | low {x u : M} : Similarity i c x u → Below u d → Cut i c d x u
  | high {x u : M} : Similarity i c x u → ¬ Below u d → Cut i c d x d

theorem Cut.typed (a : Cut i c d x u) (N : NodeLaws M) (hc : Node i c)
    (hd : InOrder d) : Node i x ∧ InOrder u := by
  cases a with
  | center => exact ⟨hc, hd⟩
  | low s _ =>
    obtain ⟨_, hx, _, hu⟩ := N.similarity_typed _ _ _ _ s
    exact ⟨hx, hu⟩
  | high s _ => exact ⟨(N.similarity_typed _ _ _ _ s).2.1, hd⟩

private theorem sim_unique (N : NodeLaws M) (a : Similarity i c x u)
    (b : Similarity i c x v) : u = v := by
  obtain ⟨hc, hx, ne, _⟩ := N.similarity_typed _ _ _ _ a
  exact (N.similarity _ _ _ hc hx ne).unique a b

theorem Cut.unique (a : Cut i c d x u) (b : Cut i c d x v) (N : NodeLaws M) : u = v := by
  have ne : ∀ x t : M, Similarity i c x t → c ≠ x :=
    fun _ _ s => (N.similarity_typed _ _ _ _ s).2.2.1
  have un : ∀ x u v : M, Similarity i c x u → Similarity i c x v → u = v :=
    fun _ _ _ => sim_unique N
  cases a <;> cases b <;> grind

theorem cut_exists (N : NodeLaws M) (hc : Node i c) (hx : Node i x) (d : M) :
    ∃! u, Cut i c d x u := by
  suffices ∃ u, Cut i c d x u by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hu, fun _ a => a.unique hu N⟩
  by_cases e : c = x
  · subst x
    exact ⟨d, .center⟩
  obtain ⟨s, hs, _⟩ := N.similarity _ _ _ hc hx e
  by_cases b : Below s d
  · exact ⟨s, .low hs b⟩
  · exact ⟨d, .high hs b⟩

theorem Cut.lt_cap (a : Cut i c d x u) (O : CutOrder M) (b : Below w u) : Below w d := by
  cases a with
  | low _ l => exact O.trans _ _ _ b l
  | _ => exact b

theorem Cut.uncap (a : Cut i c d x u) (O : CutOrder M) (b : Below u d) :
    Similarity i c x u := by
  cases a with
  | low s _ => exact s
  | _ => exact (O.irrefl _ b).elim

theorem Cut.lt_old (a : Cut i c d x u) (O : CutOrder M) (N : NodeLaws M)
    (s : Similarity i c x v) (b : Below w u) : Below w v := by
  by_cases l : Below v d
  · rwa [a.unique (.low s l) N] at b
  have wd := a.lt_cap O b
  rcases O.linear v d (N.similarity_typed _ _ _ _ s).2.2.2 (O.typed _ _ wd).2 with e|e|e
  · exact e.symm ▸ wd
  · exact (l e).elim
  · exact O.trans _ _ _ wd e

theorem Cut.old_side (a : Cut i c d x u) (b : Cut i c d y v)
    (O : CutOrder M) (N : NodeLaws M) (hc : Node i c) (s : Similarity i x y w) :
    ¬ (Below w u ∧ Below w v) := by
  rintro ⟨l, r⟩
  obtain ⟨hx, hy, _⟩ := N.similarity_typed _ _ _ _ s
  by_cases ex : c = x
  · subst x
    exact O.irrefl _ (b.lt_old O N s r)
  by_cases ey : c = y
  · subst y
    exact O.irrefl _ (a.lt_old O N (N.symm _ _ _ _ s) l)
  obtain ⟨_, sx, _⟩ := N.similarity _ _ _ hc hx ex
  obtain ⟨_, sy, _⟩ := N.similarity _ _ _ hc hy ey
  exact N.ultrametric _ _ _ _ _ _ _ (N.symm _ _ _ _ sx) sy s
    ⟨a.lt_old O N sx l, b.lt_old O N sy r⟩

theorem Cut.new_side (a : Cut i c d x u) (b : Cut i c d y v)
    (O : CutOrder M) (N : NodeLaws M) (s : Similarity i x y w) :
    ¬ (Below u v ∧ Below u w) := by
  rintro ⟨l, r⟩
  have sx := a.uncap O (b.lt_cap O l)
  have syx := N.symm _ _ _ _ s
  by_cases e : c = y
  · subst y
    exact O.irrefl _ ((sim_unique N syx sx) ▸ r : Below u u)
  obtain ⟨_, sy, _⟩ := N.similarity _ _ _ (N.similarity_typed _ _ _ _ sx).1
    (N.similarity_typed _ _ _ _ s).2.1 e
  exact N.ultrametric _ _ _ _ _ _ _ sy syx sx ⟨b.lt_old O N sy l, r⟩

theorem Cut.monotone {p q : M} (a : Cut (i+1) c d x u) (b : Cut i p d q v)
    (O : CutOrder M) (N : NodeLaws M) (pc : Parent i c p) (px : Parent i x q) :
    ¬ Below v u := by
  intro l
  have s := b.uncap O (a.lt_cap O l)
  have hc := (N.parent_typed _ _ _ pc).1
  by_cases e : c = x
  · subst x
    exact (N.similarity_typed _ _ _ _ s).2.2.1 ((N.parent _ _ hc).unique pc px)
  obtain ⟨_, t, _⟩ := N.similarity _ _ _ hc (N.parent_typed _ _ _ px).1 e
  exact N.monotone _ _ _ _ _ _ _ pc px t s (a.lt_old O N t l)

structure Path (h : ℕ) (z : ℕ → M) : Prop where
  node : ∀ i ≤ h, Node i (z i)
  parent : ∀ i < h, Parent i (z (i+1)) (z i)

variable {z : ℕ → M}

theorem Path.ofBranch (b : Branch z) (h : ℕ) : Path h z :=
  ⟨fun i _ => b.node i, fun i _ => b.parent i⟩

theorem Path.ofMarkedThrough (b : MarkedThrough h z) (marks : MarkLaws M) : Path h z :=
  ⟨fun i hi => marks.typed _ _ (b.marked i hi), b.parent⟩

abbrev Carrier (M : Type*) (h : ℕ) := M ⊕ Fin (h+1)

/-- Only node membership, parents and similarities acquire new tuples. -/
def extra (h : ℕ) (z : ℕ → M) (d : M) :
    (k : ℕ) → lang.Relations k → (Fin k → Carrier M h) → Prop
  | 1, r, a => match a 0 with
    | .inr j => r = (SortTag.nodes (r.val.1 - 1)).symbol ∧ j.val = r.val.1 - 1
    | _ => False
  | 2, r, a => match a 0, a 1 with
    | .inr j, .inr l => r = parentSymbol (r.val.1 - 2) ∧
        j.val = r.val.1 - 2 + 1 ∧ l.val = r.val.1 - 2
    | _, _ => False
  | 3, r, a => match a 0, a 1, a 2 with
    | .inr j, .inl x, .inl u | .inl x, .inr j, .inl u =>
      r = similaritySymbol (r.val.1 - 1) ∧ j.val = r.val.1 - 1 ∧
        Cut (r.val.1 - 1) (z (r.val.1 - 1)) d x u
    | _, _, _ => False
  | _, _, _ => False

@[instance_reducible] def model (h : ℕ) (z : ℕ → M) (d : M) : lang.Structure (Carrier M h) where
  RelMap {k} r a := ((∀ j, (a j).isLeft) ∧ RelMap r (Sum.elim id (fun _ => d) ∘ a)) ∨
    extra h z d k r a

theorem old_rel (h : ℕ) (z : ℕ → M) (d : M) {k : ℕ} (r : lang.Relations k)
    (a : Fin k → M) :
    letI := model h z d
    RelMap r (Sum.inl ∘ a : Fin k → Carrier M h) ↔ RelMap r a := by
  change ((∀ _ : Fin k, true = true) ∧ RelMap r a ∨ extra h z d k r (Sum.inl ∘ a)) ↔ _
  have e : ¬ extra h z d k r (Sum.inl ∘ a) := by
    match k with
    | 0 | 1 | 2 | 3 | _+4 => exact id
  simp [e]

def edge (i : ℕ) : Carrier M h → Carrier M h → Prop
  | .inl x, .inl y => Parent i x y
  | .inr j, .inr l => j.val = i+1 ∧ l.val = i
  | _, _ => False

def sim (z : ℕ → M) (d : M) (i : ℕ) : Carrier M h → Carrier M h → M → Prop
  | .inl x, .inl y, u => Similarity i x y u
  | .inr j, .inl x, u | .inl x, .inr j, u => j.val = i ∧ Cut i (z i) d x u
  | _, _, _ => False

def level (i : ℕ) : Carrier M h → Prop
  | .inl x => Node i x
  | .inr j => j.val = i

private theorem old1 (h : ℕ) (z : ℕ → M) (d : M) (r : lang.Relations 1)
    (x : M) :
    letI := model h z d
    RelMap r (![Sum.inl x] : Fin 1 → Carrier M h) ↔ RelMap r ![x] := by
  have E : (![Sum.inl x] : Fin 1 → Carrier M h) = Sum.inl ∘ ![x] := by
    funext j
    refine Fin.cases rfl ?_ j
    intro j
    exact Fin.elim0 j
  rw [E]
  exact old_rel h z d r _

private theorem old2 (h : ℕ) (z : ℕ → M) (d : M) (r : lang.Relations 2)
    (x y : M) :
    letI := model h z d
    RelMap r (![Sum.inl x, Sum.inl y] : Fin 2 → Carrier M h) ↔ RelMap r ![x, y] := by
  have E : (![Sum.inl x, Sum.inl y] : Fin 2 → Carrier M h) = Sum.inl ∘ ![x, y] := by
    funext j
    refine Fin.cases rfl ?_ j
    intro j
    refine Fin.cases rfl ?_ j
    intro j
    exact Fin.elim0 j
  rw [E]
  exact old_rel h z d r _

private theorem old3 (h : ℕ) (z : ℕ → M) (d : M) (r : lang.Relations 3)
    (x y u : M) :
    letI := model h z d
    RelMap r (![Sum.inl x, Sum.inl y, Sum.inl u] : Fin 3 → Carrier M h) ↔ RelMap r ![x, y, u] := by
  have E : (![Sum.inl x, Sum.inl y, Sum.inl u] : Fin 3 → Carrier M h) = Sum.inl ∘ ![x, y, u] := by
    funext j
    refine Fin.cases rfl ?_ j
    intro j
    refine Fin.cases rfl ?_ j
    intro j
    refine Fin.cases rfl ?_ j
    intro j
    exact Fin.elim0 j
  rw [E]
  exact old_rel h z d r _

private theorem fresh_rel (z : ℕ → M) (d : M) {k : ℕ} (r : lang.Relations k)
    (a : Fin k → Carrier M h) (j : Fin k) (hj : (a j).isLeft = false) :
    letI := model h z d
    RelMap r a ↔ extra h z d k r a := by
  refine or_iff_right ?_
  intro b
  exact Bool.false_ne_true (hj.symm.trans (b.1 j))

theorem node_iff (z : ℕ → M) (d : M) (i : ℕ) (x : Carrier M h) :
    letI := model h z d
    Node i x ↔ level i x := by
  cases x with
  | inl x => exact old1 h z d (SortTag.nodes i).symbol x
  | inr j =>
    unfold Node InSort
    rw [fresh_rel z d _ _ 0 rfl]
    cases i <;> exact and_iff_right rfl

theorem parent_iff (z : ℕ → M) (d : M) (i : ℕ) (x y : Carrier M h) :
    letI := model h z d
    Parent i x y ↔ edge i x y := by
  unfold Parent
  cases x <;> cases y
  · exact old2 h z d (parentSymbol i) _ _
  · exact fresh_rel z d _ _ 1 rfl
  · exact fresh_rel z d _ _ 0 rfl
  · rw [fresh_rel z d _ _ 0 rfl]
    exact and_iff_right rfl

theorem similarity_iff (z : ℕ → M) (d : M) (i : ℕ) (x y t : Carrier M h) :
    letI := model h z d
    Similarity i x y t ↔ ∃ u, t = .inl u ∧ sim z d i x y u := by
  unfold Similarity
  cases t with
  | inr t =>
    rw [fresh_rel z d _ _ 2 rfl]
    simp only [reduceCtorEq, false_and, exists_false]
    cases x <;> cases y <;> rfl
  | inl t =>
    simp only [Sum.inl.injEq, exists_eq_left']
    cases x <;> cases y
    · exact old3 h z d (similaritySymbol i) _ _ _
    · rw [fresh_rel z d _ _ 1 rfl]
      cases i <;> exact and_iff_right rfl
    · rw [fresh_rel z d _ _ 0 rfl]
      cases i <;> exact and_iff_right rfl
    · exact fresh_rel z d _ _ 0 rfl

theorem inOrder_old (h : ℕ) (z : ℕ → M) (d x : M) :
    letI := model h z d
    InOrder (.inl x : Carrier M h) ↔ InOrder x :=
  old1 h z d SortTag.order.symbol x

theorem below_old (h : ℕ) (z : ℕ → M) (d x y : M) :
    letI := model h z d
    Below (.inl x : Carrier M h) (.inl y) ↔ Below x y :=
  old2 h z d ltSymbol x y

theorem threshold_iff (z : ℕ → M) (d : M) (k : ℕ) (x : Carrier M h) :
    letI := model h z d
    Threshold k x ↔ ∃ t, x = .inl t ∧ Threshold k t := by
  cases x with
  | inl x =>
    simp only [Sum.inl.injEq, exists_eq_left']
    exact old1 h z d (thresholdSymbol k) x
  | inr j =>
    unfold Threshold
    rw [fresh_rel z d _ _ 0 rfl]
    simp only [reduceCtorEq, false_and, exists_false]
    apply iff_false_intro
    intro a
    match k with
    | 0 | 1 | _+2 =>
      have b := congrArg Subtype.val a.1
      cases b

private theorem sim_typed (p : Path h z) (N : NodeLaws M) (hd : InOrder d)
    {a b : Carrier M h} (s : sim z d i a b u) :
    level i a ∧ level i b ∧ a ≠ b ∧ InOrder u := by
  cases a <;> cases b
  · obtain ⟨ha, hb, ne, hu⟩ := N.similarity_typed _ _ _ _ s
    exact ⟨ha, hb, fun e => ne (Sum.inl.inj e), hu⟩
  · rename_i x j
    obtain ⟨e, t⟩ := s
    obtain ⟨hx, hu⟩ := t.typed N (p.node i (by omega)) hd
    exact ⟨hx, e, by simp, hu⟩
  · rename_i j x
    obtain ⟨e, t⟩ := s
    obtain ⟨hx, hu⟩ := t.typed N (p.node i (by omega)) hd
    exact ⟨e, hx, by simp, hu⟩
  · exact False.elim s

private theorem sim_exists (p : Path h z) (N : NodeLaws M) (d : M)
    {a b : Carrier M h} (ha : level i a) (hb : level i b) (ne : a ≠ b) :
    ∃! u, sim z d i a b u := by
  cases a <;> cases b <;> simp only [level, sim] at ha hb ⊢
  · exact N.similarity _ _ _ ha hb (fun e => ne (congrArg Sum.inl e))
  · simp only [hb, true_and]
    exact cut_exists N (p.node i (by omega)) ha d
  · simp only [ha, true_and]
    exact cut_exists N (p.node i (by omega)) hb d
  · exact (ne (congrArg Sum.inr (Fin.ext (ha.trans hb.symm)))).elim

private theorem sim_ultra (p : Path h z) (O : CutOrder M) (N : NodeLaws M)
    {a b f : Carrier M h} (s : sim z d i a b u) (t : sim z d i b f v)
    (r : sim z d i a f w) : ¬ (Below w u ∧ Below w v) := by
  cases a <;> cases b <;> cases f <;> simp only [sim] at s t r
  · exact N.ultrametric _ _ _ _ _ _ _ s t r
  · exact fun l => r.2.new_side t.2 O N s l.symm
  · obtain ⟨e, sc⟩ := s
    exact sc.old_side t.2 O N (p.node i (by omega)) r
  · exact r.2.new_side s.2 O N (N.symm _ _ _ _ t)

private theorem sim_mono (p : Path h z) (O : CutOrder M) (N : NodeLaws M)
    {a b f g : Carrier M h} (pa : edge i a f) (pb : edge i b g)
    (s : sim z d (i+1) a b u) (t : sim z d i f g v) : ¬ Below v u := by
  cases a <;> cases f <;> cases b <;> cases g <;> simp only [edge, sim] at pa pb s t
  · exact N.monotone _ _ _ _ _ _ _ pa pb s t
  · obtain ⟨e, sc⟩ := s
    exact sc.monotone t.2 O N (p.parent i (by omega)) pa
  · obtain ⟨e, sc⟩ := s
    exact sc.monotone t.2 O N (p.parent i (by omega)) pb

theorem Cut.floor (a : Cut i c d x u) (N : NodeLaws M)
    (hd : ∀ t, Threshold 0 t → ¬ Below d t) {t : M} (ht : Threshold 0 t) :
    ¬ Below u t := by
  cases a with
  | low s _ => exact N.floor _ _ _ _ _ s ht
  | _ => exact hd _ ht

/-- A finite path may be copied at any cut at or above the similarity floor.
All eight node axioms hold in the expanded first-order structure. -/
theorem nodeLaws (p : Path h z) (O : CutOrder M) (N : NodeLaws M)
    (hd : InOrder d) (floor : ∀ t, Threshold 0 t → ¬ Below d t) :
    letI := model h z d
    NodeLaws (Carrier M h) := by
  let _ := model h z d
  constructor
  · intro i a b e
    rw [parent_iff z d] at e
    rw [node_iff z d, node_iff z d]
    cases a <;> cases b
    · exact N.parent_typed _ _ _ e
    · exact False.elim e
    · exact False.elim e
    · exact e
  · intro i a ha
    rw [node_iff z d] at ha
    simp only [parent_iff z d]
    cases a with
    | inl x =>
      obtain ⟨q, hq, uq⟩ := N.parent i x ha
      refine ⟨.inl q, hq, ?_⟩
      rintro (y|j) e
      · exact congrArg Sum.inl (uq y e)
      · exact False.elim e
    | inr j =>
      change j.val = i+1 at ha
      refine ⟨.inr ⟨i, by omega⟩, ⟨ha, rfl⟩, ?_⟩
      rintro (y|l) e
      · exact False.elim e
      · exact congrArg Sum.inr (Fin.ext e.2)
  · intro i a b t s
    obtain ⟨u, rfl, su⟩ := (similarity_iff z d _ _ _ _).mp s
    rw [node_iff z d, node_iff z d, inOrder_old h z d]
    exact sim_typed p N hd su
  · intro i a b ha hb ne
    obtain ⟨u, s, un⟩ := sim_exists p N d ((node_iff z d _ _).mp ha)
      ((node_iff z d _ _).mp hb) ne
    refine ⟨.inl u, (similarity_iff z d _ _ _ _).mpr ⟨u, rfl, s⟩, ?_⟩
    intro t ht
    obtain ⟨v, rfl, sv⟩ := (similarity_iff z d _ _ _ _).mp ht
    exact congrArg Sum.inl (un v sv)
  · intro i a b t s
    obtain ⟨u, rfl, su⟩ := (similarity_iff z d _ _ _ _).mp s
    refine (similarity_iff z d _ _ _ _).mpr ⟨u, rfl, ?_⟩
    cases a <;> cases b
    · exact N.symm _ _ _ _ su
    all_goals exact su
  · intro i a b t q s hq
    obtain ⟨u, rfl, su⟩ := (similarity_iff z d _ _ _ _).mp s
    obtain ⟨v, rfl, hv⟩ := (threshold_iff z d _ _).mp hq
    rw [below_old h z d]
    cases a <;> cases b <;> simp only [sim] at su
    · exact N.floor _ _ _ _ _ su hv
    · exact su.2.floor N floor hv
    · exact su.2.floor N floor hv
  · intro i a b f t q r s l m
    obtain ⟨u, rfl, su⟩ := (similarity_iff z d _ _ _ _).mp s
    obtain ⟨v, rfl, sv⟩ := (similarity_iff z d _ _ _ _).mp l
    obtain ⟨w, rfl, sw⟩ := (similarity_iff z d _ _ _ _).mp m
    rw [below_old h z d, below_old h z d]
    exact sim_ultra p O N su sv sw
  · intro i a b f g t q pa pb s l
    obtain ⟨u, rfl, su⟩ := (similarity_iff z d _ _ _ _).mp s
    obtain ⟨v, rfl, sv⟩ := (similarity_iff z d _ _ _ _).mp l
    rw [below_old h z d]
    exact sim_mono p O N ((parent_iff z d _ _ _).mp pa) ((parent_iff z d _ _ _).mp pb) su sv

theorem nodeLaws_of_order (p : Path h z) (O : OrderLaws M) (N : NodeLaws M)
    (hd : InOrder d) (floor : ¬ Below d (O.value 0)) :
    letI := model h z d
    NodeLaws (Carrier M h) := by
  apply nodeLaws p (.ofOrderLaws O) N hd
  intro t ht
  rwa [(O.threshold_iff _ _).mp ht]

/-- The new path is indexed by the levels up to and including h. -/
def copy (h : ℕ) (i : ℕ) : Carrier M h := .inr ⟨min i h, by omega⟩

theorem copy_path (h : ℕ) (z : ℕ → M) (d : M) :
    letI := model h z d
    Path h (copy h : ℕ → Carrier M h) := by
  let _ := model h z d
  constructor
  · intro i hi
    rw [node_iff z d]
    exact min_eq_left hi
  · intro i hi
    rw [parent_iff z d]
    exact ⟨min_eq_left hi, min_eq_left hi.le⟩

theorem copy_similarity (z : ℕ → M) (d : M) (hi : i ≤ h) (x u : M) :
    letI := model h z d
    Similarity i (copy h i) (.inl x) (.inl u) ↔ Cut i (z i) d x u := by
  rw [similarity_iff z d]
  simp only [Sum.inl.injEq, exists_eq_left']
  exact and_iff_right (min_eq_left hi)

theorem copy_center (z : ℕ → M) (d : M) (hi : i ≤ h) :
    letI := model h z d
    Similarity i (copy h i) (.inl (z i)) (.inl d) :=
  (copy_similarity z d hi _ _).mpr .center

private theorem weak_trans (O : CutOrder M) (a : u = v ∨ Below u v)
    (b : v = w ∨ Below v w) : u = w ∨ Below u w := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact .inr a
  exact .inr (O.trans _ _ _ a b)

theorem Cut.ball (a : Cut i c d x u) (O : CutOrder M) (N : NodeLaws M)
    (hc : Node i c) (hd : InOrder d) (t : M) :
    (t = u ∨ Below t u) ↔ (t = d ∨ Below t d) ∧ NodeBall i c t x := by
  have hx := (a.typed N hc hd).1
  cases a with
  | center => exact ⟨fun l => ⟨l, hx, .inl rfl⟩, And.left⟩
  | low s l =>
    refine ⟨fun b => ⟨weak_trans O b (.inr l), hx, .inr ⟨_, s, b⟩⟩, ?_⟩
    rintro ⟨_, _, e|⟨v, sv, b⟩⟩
    · exact ((N.similarity_typed _ _ _ _ s).2.2.1 e).elim
    · rwa [← sim_unique N s sv] at b
  | @high x v s l =>
    have le := (O.linear d v hd (N.similarity_typed _ _ _ _ s).2.2.2).imp_right
      (fun b => b.resolve_right l)
    exact ⟨fun b => ⟨b, hx, .inr ⟨v, s, weak_trans O b le⟩⟩, And.left⟩

/-- The copy belongs to exactly the old classes of its center through d.
There are no old members of its ball at a higher threshold. -/
theorem copy_ball (p : Path h z) (O : CutOrder M) (N : NodeLaws M)
    (hd : InOrder d) (hi : i ≤ h) (t x : M) :
    letI := model h z d
    NodeBall i (copy h i) (.inl t) (.inl x) ↔
      (t = d ∨ Below t d) ∧ NodeBall i (z i) t x := by
  let _ := model h z d
  constructor
  · rintro ⟨_, e|⟨s, hs, b⟩⟩
    · cases e
    obtain ⟨v, rfl, _⟩ := (similarity_iff z d _ _ _ _).mp hs
    rw [Sum.inl.injEq, below_old h z d] at b
    exact (((copy_similarity z d hi x v).mp hs).ball O N (p.node _ hi) hd t).mp b
  · intro a
    obtain ⟨v, hv, _⟩ := cut_exists N (p.node _ hi) a.2.1 d
    refine ⟨(node_iff z d _ _).mpr a.2.1, .inr ⟨.inl v,
      (copy_similarity z d hi _ _).mpr hv, ?_⟩⟩
    rw [Sum.inl.injEq, below_old h z d]
    exact (hv.ball O N (p.node _ hi) hd t).mpr a

theorem fresh_sort (z : ℕ → M) (d : M) (s : SortTag) (j : Fin (h+1)) :
    letI := model h z d
    InSort s (.inr j : Carrier M h) ↔ s = .nodes j.val := by
  let _ := model h z d
  cases s with
  | nodes i =>
    change Node i _ ↔ _
    rw [node_iff z d]
    exact ⟨fun e => congrArg SortTag.nodes (Eq.symm e), fun e => (SortTag.nodes.inj e).symm⟩
  | order =>
    unfold InSort
    rw [fresh_rel z d _ _ 0 rfl]
    constructor
    · intro a
      have b := congrArg Subtype.val a.1
      cases b
    · intro e
      cases e
  | vertices i =>
    unfold InSort
    rw [fresh_rel z d _ _ 0 rfl]
    constructor
    · intro a
      cases i <;> have b := congrArg Subtype.val a.1 <;> cases b
    · intro e
      cases e

theorem inOrder_iff (z : ℕ → M) (d : M) (a : Carrier M h) :
    letI := model h z d
    InOrder a ↔ ∃ x, a = .inl x ∧ InOrder x := by
  cases a with
  | inl x => simp only [inOrder_old h z d, Sum.inl.injEq, exists_eq_left']
  | inr j =>
    unfold InOrder
    rw [fresh_sort z d]
    simp

theorem below_iff (z : ℕ → M) (d : M) (a b : Carrier M h) :
    letI := model h z d
    Below a b ↔ ∃ x y, a = .inl x ∧ b = .inl y ∧ Below x y := by
  cases a <;> cases b
  · simp [below_old h z d]
  all_goals
    unfold Below
    simp only [reduceCtorEq, false_and, and_false, exists_false]
  · exact fresh_rel z d _ _ 1 rfl
  · exact fresh_rel z d _ _ 0 rfl
  · rw [fresh_rel z d _ _ 0 rfl]
    apply iff_false_intro
    intro a
    have b := congrArg Subtype.val a.1
    cases b

theorem cutOrder (h : ℕ) (z : ℕ → M) (d : M) (O : CutOrder M) :
    letI := model h z d
    CutOrder (Carrier M h) := by
  let _ := model h z d
  constructor
  · intro a b l
    obtain ⟨x, y, rfl, rfl, s⟩ := (below_iff z d _ _).mp l
    rw [inOrder_old h z d, inOrder_old h z d]
    exact O.typed _ _ s
  · intro a l
    obtain ⟨x, y, rfl, e, s⟩ := (below_iff z d _ _).mp l
    cases e
    exact O.irrefl _ s
  · intro a b f l r
    obtain ⟨x, y, rfl, rfl, s⟩ := (below_iff z d _ _).mp l
    obtain ⟨u, v, e, rfl, t⟩ := (below_iff z d _ _).mp r
    cases e
    exact (below_old h z d _ _).mpr (O.trans _ _ _ s t)
  · intro a b ha hb
    obtain ⟨x, rfl, hx⟩ := (inOrder_iff z d _).mp ha
    obtain ⟨y, rfl, hy⟩ := (inOrder_iff z d _).mp hb
    rw [Sum.inl.injEq, below_old h z d, below_old h z d]
    exact O.linear _ _ hx hy

theorem orderLaws (h : ℕ) (z : ℕ → M) (d : M) (O : OrderLaws M) :
    letI := model h z d
    OrderLaws (Carrier M h) := by
  let _ := model h z d
  have C := cutOrder h z d (.ofOrderLaws O)
  refine ⟨?_, C.typed, C.irrefl, C.trans, C.linear, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t ne a hs ht
    cases a with
    | inl x =>
      exact O.disjoint s t ne x ((old1 h z d s.symbol x).mp hs) ((old1 h z d t.symbol x).mp ht)
    | inr j =>
      exact ne (((fresh_sort z d _ _).mp hs).trans ((fresh_sort z d _ _).mp ht).symm)
  · intro a b l
    obtain ⟨x, y, rfl, rfl, s⟩ := (below_iff z d _ _).mp l
    obtain ⟨u, l, r⟩ := O.dense _ _ s
    exact ⟨.inl u, (below_old h z d _ _).mpr l, (below_old h z d _ _).mpr r⟩
  · intro a ha
    obtain ⟨x, rfl, hx⟩ := (inOrder_iff z d _).mp ha
    obtain ⟨y, l⟩ := O.noMin _ hx
    exact ⟨.inl y, (below_old h z d _ _).mpr l⟩
  · intro a ha
    obtain ⟨x, rfl, hx⟩ := (inOrder_iff z d _).mp ha
    obtain ⟨y, l⟩ := O.noMax _ hx
    exact ⟨.inl y, (below_old h z d _ _).mpr l⟩
  · intro k a ha
    obtain ⟨x, rfl, hx⟩ := (threshold_iff z d _ _).mp ha
    exact (inOrder_old h z d _).mpr (O.threshold_mem _ _ hx)
  · intro k
    obtain ⟨x, hx, ux⟩ := O.singleton k
    refine ⟨.inl x, (threshold_iff z d _ _).mpr ⟨x, rfl, hx⟩, ?_⟩
    intro a ha
    obtain ⟨y, rfl, hy⟩ := (threshold_iff z d _ _).mp ha
    exact congrArg Sum.inl (ux _ hy)
  · intro k a b ha hb
    obtain ⟨x, rfl, hx⟩ := (threshold_iff z d _ _).mp ha
    obtain ⟨y, rfl, hy⟩ := (threshold_iff z d _ _).mp hb
    exact (below_old h z d _ _).mpr (O.increasing _ _ _ hx hy)

/-- Off the diagonal the new similarity is the smaller of d and the old
similarity. The diagonal case is given by `copy_center`. -/
theorem copy_min (z : ℕ → M) (d : M) (hi : i ≤ h) (N : NodeLaws M)
    (s : Similarity i (z i) x v) [Decidable (Below v d)] :
    letI := model h z d
    Similarity i (copy h i) (.inl x) (.inl u) ↔ u = if Below v d then v else d := by
  rw [copy_similarity z d hi]
  have a : Cut i (z i) d x (if Below v d then v else d) := by
    split
    · exact .low s ‹_›
    · exact .high s ‹_›
  exact ⟨fun b => b.unique a N, fun e => e.symm ▸ a⟩

theorem copy_alone (p : Path h z) (O : CutOrder M) (N : NodeLaws M)
    (hd : InOrder d) (hi : i ≤ h) {t : M} (lt : Below d t) (a : Carrier M h) :
    letI := model h z d
    NodeBall i (copy h i) (.inl t) a ↔ a = copy h i := by
  let _ := model h z d
  constructor
  · intro b
    cases a with
    | inl x =>
      rcases ((copy_ball p O N hd hi t x).mp b).1 with e|e
      · subst t
        exact (O.irrefl _ lt).elim
      · exact (O.irrefl _ (O.trans _ _ _ lt e)).elim
    | inr j =>
      have e : j.val = i := (node_iff z d _ _).mp b.1
      exact congrArg Sum.inr (Fin.ext (e.trans (min_eq_left hi).symm))
  · rintro rfl
    exact ⟨(copy_path h z d).node i hi, .inl rfl⟩

end VCSimpler.FO.Auxiliary.Clone
