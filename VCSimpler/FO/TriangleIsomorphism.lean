module

public import VCSimpler.FO.TriangleModel
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Countable.Basic
import Mathlib.Order.Ideal

/-! # Lifting an isomorphism of the centers

Match finite sets of tips closed under partners. A test involving a proposed
triangle pulls back to an actual pattern, so soundness licenses the request
in T3. Each move adds at most one center carrying matched tips, so tests
through size k + r suffice for r moves from k such centers. In countable
graphs, alternating requests exhaust both sides. -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open TrianglePattern

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {P : Tests V} {Q : Tests W}

/-- The specified equivalence of centers preserves the allowed ordered tests. -/
def Respects (P : Tests V) (Q : Tests W) (e : {x // Owner G x} ≃ {y // Owner H y}) : Prop :=
  ∀ k, 6 ≤ k → ∀ (c : Fin k → V) (d : Fin k → W),
    (∀ i, ∃ h : Owner G (c i), (e ⟨c i, h⟩).val = d i) → (P k c ↔ Q k d)

variable {e : {x // Owner G x} ≃ {y // Owner H y}}

/-- Agreement on all ordered center tests up to and including size n. -/
def RespectsUpTo (P : Tests V) (Q : Tests W) (e : {x // Owner G x} ≃ {y // Owner H y})
    (n : ℕ) : Prop :=
  ∀ k, 6 ≤ k → k ≤ n → ∀ (c : Fin k → V) (d : Fin k → W),
    (∀ i, ∃ h : Owner G (c i), (e ⟨c i, h⟩).val = d i) → (P k c ↔ Q k d)

theorem Respects.upTo (he : Respects P Q e) (n : ℕ) : RespectsUpTo P Q e n :=
  fun k hk _ => he k hk

theorem RespectsUpTo.mono {m n : ℕ} (he : RespectsUpTo P Q e n) (h : m ≤ n) :
    RespectsUpTo P Q e m :=
  fun k hk hkm => he k hk (hkm.trans h)

theorem RespectsUpTo.symm {n : ℕ} (he : RespectsUpTo P Q e n) :
    RespectsUpTo Q P e.symm n := by
  intro k hk hn d c h
  refine (he k hk hn c d ?_).symm
  intro i
  obtain ⟨hd, hi⟩ := h i
  let o := e.symm ⟨d i, hd⟩
  have hc : Owner G (c i) := hi ▸ o.property
  refine ⟨hc, ?_⟩
  have ho : (⟨c i, hc⟩ : {x // Owner G x}) = o := Subtype.ext hi.symm
  rw [ho]
  exact congrArg Subtype.val (e.apply_symm_apply _)

theorem Respects.symm (he : Respects P Q e) : Respects Q P e.symm :=
  fun k hk => (he.upTo k).symm k hk le_rfl

/-- The tips in D lie over at most n centers. Several triangles can share a center. -/
def Covered (G : SimpleGraph V) (D : Set V) (n : ℕ) : Prop :=
  ∃ s : Finset V, s.card ≤ n ∧ D ⊆ Over G (s : Set V)

private theorem Covered.mono {D : Set V} {n m : ℕ} (h : Covered G D n) (le : n ≤ m) :
    Covered G D m := by
  obtain ⟨s, hs, sub⟩ := h
  exact ⟨s, hs.trans le, sub⟩

private theorem Covered.insert_pair {D : Set V} {n : ℕ} (h : Covered G D n)
    {o x y : V} (ho : Owner G o) (t : Tri G o x y) :
    Covered G (insert x (insert y D)) (n + 1) := by
  classical
  obtain ⟨s, hs, sub⟩ := h
  refine ⟨insert o s, (Finset.card_insert_le ..).trans (Nat.succ_le_succ hs), ?_⟩
  rintro a (rfl | rfl | ha)
  · exact ⟨o, Finset.mem_insert_self .., ho, t.1⟩
  · exact ⟨o, Finset.mem_insert_self .., ho, t.2.1⟩
  obtain ⟨z, hz, own, adj⟩ := sub ha
  exact ⟨z, Finset.mem_insert_of_mem hz, own, adj⟩

/-- Only the distinguished position can use a center outside the old cover. -/
theorem NewTest.size_le {D A B : Set V} {o : V} {n k : ℕ} {i : Fin k} {c : Fin k → V}
    (test : NewTest G D A B o i c) (L : Laws G) (h : Covered G D n) : k ≤ n + 1 := by
  classical
  obtain ⟨s, hs, sub⟩ := h
  obtain ⟨inj, hi, a, b, old, _⟩ := test
  have incl : Finset.univ.image c ⊆ insert o s := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    by_cases hj : j = i
    · simp [hj, hi]
    obtain ⟨ha, _, own, t, _⟩ := old j hj
    obtain ⟨p, hp, op, adj⟩ := sub ha
    rw [owner_unique L op own adj t.1]
    exact Finset.mem_insert_of_mem hp
  have le := (Finset.card_le_card incl).trans
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ hs))
  simpa only [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] using le

private theorem links_of_iff {s : Prop} {A B : Set V} {C D : Set W}
    {x y : V} {u v : W} (ax : x ∈ A ↔ u ∈ C) (ay : y ∈ A ↔ v ∈ C)
    (bx : x ∈ B ↔ u ∈ D) (by' : y ∈ B ↔ v ∈ D) :
    Links s A B x y ↔ Links s C D u v := by
  simp only [Links, ax, ay, bx, by']

private theorem links_reverse {k : ℕ} {i j : Fin k} {x y a b : V}
    (h : Links (Single i j) {z | G.Adj x z} {z | G.Adj y z} a b) :
    Links (Single j i) {z | G.Adj a z} {z | G.Adj b z} x y := by
  have hs : Single j i ↔ Single i j := ⟨adj_symm, adj_symm⟩
  by_cases s : Single i j <;>
    simp only [Links, hs, s, ↓reduceIte, Set.mem_ofPred_eq, G.adj_comm a x,
      G.adj_comm a y, G.adj_comm b x, G.adj_comm b y] at * <;> tauto

/-- A back-and-forth game starting with the pairs in R already matched.
At every move either side may choose any vertex. The response extends the
relation, and at the end equality and adjacency agree on all matched pairs. -/
def GraphMoves (G : SimpleGraph V) (H : SimpleGraph W) : ℕ → (V → W → Prop) → Prop
  | 0, R => ∀ ⦃x y a b⦄, R x y → R a b → (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b)
  | r + 1, R =>
    (∀ x, ∃ y S, R ≤ S ∧ S x y ∧ GraphMoves G H r S) ∧
    (∀ y, ∃ x S, R ≤ S ∧ S x y ∧ GraphMoves G H r S)

theorem GraphMoves.pairs {R : V → W → Prop} {r : ℕ} (h : GraphMoves G H r R)
    {x y a b} (hxy : R x y) (hab : R a b) : (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b) := by
  induction r generalizing R with
  | zero => exact h hxy hab
  | succ r ih =>
    obtain ⟨_, S, le, _, hs⟩ := h.1 x
    exact ih hs (le x y hxy) (le a b hab)

/-- A partial bijection of tips. The centers are already fixed by `e`. -/
structure TipMatch (e : {x // Owner G x} ≃ {y // Owner H y}) where
  rel : V → W → Prop
  leftFin : {x | ∃ y, rel x y}.Finite
  rightFin : {y | ∃ x, rel x y}.Finite
  leftClosed : ClosedTips G {x | ∃ y, rel x y}
  rightClosed : ClosedTips H {y | ∃ x, rel x y}
  centers : ∀ {x y}, rel x y → ∀ o : {x // Owner G x}, G.Adj o.val x ↔ H.Adj (e o).val y
  pairs : ∀ {x y a b}, rel x y → rel a b → (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b)

namespace TipMatch

def empty (e : {x // Owner G x} ≃ {y // Owner H y}) : TipMatch e where
  rel _ _ := False
  leftFin := by simp
  rightFin := by simp
  leftClosed _ h := h.choose_spec.elim
  rightClosed _ h := h.choose_spec.elim
  centers h := h.elim
  pairs h := h.elim

instance : Preorder (TipMatch e) where
  le p q := ∀ ⦃x y⦄, p.rel x y → q.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ hp hq _ _ h := hq (hp h)

def flip (p : TipMatch e) : TipMatch e.symm where
  rel y x := p.rel x y
  leftFin := p.rightFin
  rightFin := p.leftFin
  leftClosed := p.rightClosed
  rightClosed := p.leftClosed
  centers h o := by simpa using (p.centers h (e.symm o)).symm
  pairs h k := ⟨(p.pairs h k).1.symm, (p.pairs h k).2.symm⟩

def left (p : TipMatch e) : Set V := {x | ∃ y, p.rel x y}
def right (p : TipMatch e) : Set W := {y | ∃ x, p.rel x y}

/-- Both sides of a match use at most n centers for their tips. -/
def Bounded (p : TipMatch e) (n : ℕ) : Prop :=
  Covered G p.left n ∧ Covered H p.right n

private theorem exists_bound (p : TipMatch e) : ∃ n, p.Bounded n := by
  classical
  have cover {X : Type} {J : SimpleGraph X} {D : Set X} (fin : D.Finite)
      (cl : ClosedTips J D) : ∃ n, Covered J D n := by
    let f (x : D) := (cl x.val x.property).choose
    let _ := fin.fintype
    let s := Finset.univ.image f
    refine ⟨s.card, s, le_rfl, fun x hx => ?_⟩
    obtain ⟨y, ho, t, _⟩ := (cl x hx).choose_spec
    exact ⟨f ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩, ho, t.1⟩
  obtain ⟨n, hn⟩ := cover p.leftFin p.leftClosed
  obtain ⟨m, hm⟩ := cover p.rightFin p.rightClosed
  exact ⟨max n m, hn.mono (le_max_left ..), hm.mono (le_max_right ..)⟩

/-- The old neighbors to request for the image of a new tip. -/
private def neighbors (p : TipMatch e) (x : V) : Set W :=
  {y | ∃ a, p.rel a y ∧ G.Adj x a}

private theorem mem_neighbors (p : TipMatch e) {a : V} {b : W} (h : p.rel a b) (x : V) :
    G.Adj x a ↔ b ∈ p.neighbors x := by
  refine ⟨fun ha => ⟨a, h, ha⟩, ?_⟩
  rintro ⟨u, hu, hx⟩
  exact ((p.pairs hu h).1.mpr rfl) ▸ hx

/-- Pull the old triangles back along the match. At the distinguished
position use the actual source triangle whose neighbors we requested. -/
private theorem allowed (p : TipMatch e) (M : Laws H) (sG : Sound G P)
    {n : ℕ} (hp : Covered H p.right n) (he : RespectsUpTo P Q e (n + 1))
    (o : {x // Owner G x}) {x y : V} (t : Tri G o.val x y)
    (k : ℕ) (hk : 6 ≤ k) (i : Fin k) (d : Fin k → W)
    (test : NewTest H p.right (p.neighbors x) (p.neighbors y) (e o).val i d) :
    Q k d := by
  have bound := test.size_le M hp
  obtain ⟨inj, hi, a, b, old, links⟩ := test
  have owners (j) : Owner H (d j) := by
    by_cases hj : j = i
    · rw [hj, hi]
      exact (e o).property
    exact (old j hj).2.2.1
  let c (j) := e.symm ⟨d j, owners j⟩
  have ec (j) : (e (c j)).val = d j := congrArg Subtype.val (e.apply_symm_apply _)
  have ci : c i = o := e.injective (Subtype.ext ((ec i).trans hi))
  have pull (j) : ∃ u v, Tri G (c j).val u v ∧
      (j = i → u = x ∧ v = y) ∧ (j ≠ i → p.rel u (a j) ∧ p.rel v (b j)) := by
    by_cases hj : j = i
    · exact ⟨x, y, by rw [hj, ci]; exact t, fun _ => ⟨rfl, rfl⟩, fun hn => (hn hj).elim⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, _, tr, _⟩ := old j hj
    refine ⟨u, v, ⟨(p.centers hu (c j)).mpr ?_, (p.centers hv (c j)).mpr ?_,
      (p.pairs hu hv).2.mpr tr.2.2⟩, fun h => (hj h).elim, fun _ => ⟨hu, hv⟩⟩
    · rw [ec]; exact tr.1
    · rw [ec]; exact tr.2.1
  choose u v tr atNew atOld using pull
  have fromNew (j) (hj : j ≠ i) :
      Links (Single i j) {z | G.Adj (u i) z} {z | G.Adj (v i) z} (u j) (v j) := by
    rw [(atNew i rfl).1, (atNew i rfl).2]
    obtain ⟨hu, hv⟩ := atOld j hj
    refine (links_of_iff ?_ ?_ ?_ ?_).mpr (old j hj).2.2.2.2
    · exact p.mem_neighbors hu x
    · exact p.mem_neighbors hv x
    · exact p.mem_neighbors hu y
    · exact p.mem_neighbors hv y
  apply (he k hk bound (fun j => (c j).val) d (fun j => ⟨(c j).property, ec j⟩)).mp
  refine sG k hk _ u v ⟨?_, fun j => ⟨(c j).property, tr j⟩, ?_⟩
  · intro j l h
    apply inj
    rw [← ec j, ← ec l, show c j = c l from Subtype.ext h]
  · intro j l h
    by_cases hj : j = i
    · subst j; exact fromNew l h.symm
    by_cases hl : l = i
    · subst l; exact links_reverse (fromNew j hj)
    obtain ⟨hu, hv⟩ := atOld j hj
    obtain ⟨hu', hv'⟩ := atOld l hl
    refine (links_of_iff ?_ ?_ ?_ ?_).mpr (links j l hj hl h)
    · exact (p.pairs hu hu').2
    · exact (p.pairs hu hv').2
    · exact (p.pairs hv hu').2
    · exact (p.pairs hv hv').2

private theorem tip_left (p : TipMatch e) {x : V} (hx : x ∈ p.left) : Tip G x := by
  obtain ⟨o, y, ho, t, _⟩ := p.leftClosed x hx
  exact ⟨o, y, ho, t⟩

private theorem neighbors_indep (p : TipMatch e) (L : Laws G) {x : V} (hx : Tip G x) :
    Independent H (p.neighbors x) := by
  rintro _ ⟨a, ha, ea⟩ _ ⟨b, hb, eb⟩ h
  exact tips_triangle_free L hx (p.tip_left ⟨_, ha⟩) (p.tip_left ⟨_, hb⟩)
    ⟨ea, eb, (p.pairs ha hb).2.mpr h⟩

private theorem neighbors_foreign (p : TipMatch e) (L : Laws G) (o : {x // Owner G x})
    {x y : V} (t : Tri G o.val x y) (hy : y ∉ p.left) {b : W}
    (hb : b ∈ p.neighbors x) : ¬ H.Adj (e o).val b := by
  obtain ⟨a, ha, ea⟩ := hb
  intro h
  exact same_owner_blank L o.property t ((p.centers ha o).mpr h)
    (fun eq => hy (eq ▸ (show a ∈ p.left from ⟨_, ha⟩))) ea

/-- Request the two new tips with exactly the source incidences. -/
private theorem realize (p : TipMatch e) (L : Laws G) (M : Laws H) (sG : Sound G P)
    {n : ℕ} (hp : Covered H p.right n) (he : RespectsUpTo P Q e (n + 1))
    (tH : T3 H Q) (o : {x // Owner G x})
    {x y : V} (t : Tri G o.val x y) (hx : x ∉ p.left) (hy : y ∉ p.left) :
    ∃ u v, Tri H (e o).val u v ∧ u ∉ p.right ∧ v ∉ p.right ∧
      ∀ ⦃a b⦄, p.rel a b → (G.Adj x a ↔ H.Adj u b) ∧ (G.Adj y a ↔ H.Adj v b) := by
  have sub (z : V) : p.neighbors z ⊆ p.right := by
    rintro _ ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  have dis : Disjoint (p.neighbors x) (p.neighbors y) := by
    apply Set.disjoint_left.mpr
    rintro b ⟨a, ha, ea⟩ hb
    exact cross_matching L o.property t (p.tip_left ⟨b, ha⟩)
      ⟨ea.symm, ((p.mem_neighbors ha y).mpr hb).symm⟩
  have foreign : ∀ b ∈ p.neighbors x ∪ p.neighbors y, ¬ H.Adj (e o).val b := by
    rintro b (h | h)
    · exact p.neighbors_foreign L o t hy h
    · exact p.neighbors_foreign L o t.flip hx h
  obtain ⟨u, v, tr, hu, hv, edges⟩ :=
    tH _ (e o).property p.right _ _ p.rightFin p.rightClosed (sub x) (sub y)
      (p.neighbors_indep L ⟨_, _, o.property, t⟩)
      (p.neighbors_indep L ⟨_, _, o.property, t.flip⟩)
      dis foreign (p.allowed M sG hp he o t)
  refine ⟨u, v, tr, hu, hv, fun a b h => ?_⟩
  have h' := edges b ⟨a, h⟩
  exact ⟨(p.mem_neighbors h x).trans h'.1.symm, (p.mem_neighbors h y).trans h'.2.symm⟩

private theorem closed_insert {D : Set V} (h : ClosedTips G D)
    {o x y : V} (ho : Owner G o) (t : Tri G o x y) :
    ClosedTips G (insert x (insert y D)) := by
  rintro a (rfl | rfl | ha)
  · exact ⟨o, y, ho, t, .inr (.inl rfl)⟩
  · exact ⟨o, x, ho, t.flip, .inl rfl⟩
  · obtain ⟨z, b, hz, tr, hb⟩ := h a ha
    exact ⟨z, b, hz, tr, .inr (.inr hb)⟩

private theorem partner_fresh (p : TipMatch e) (L : Laws G) {o x y : V}
    (ho : Owner G o) (t : Tri G o x y) (hx : x ∉ p.left) : y ∉ p.left := by
  intro hy
  obtain ⟨z, a, hz, tr, ha⟩ := p.leftClosed y hy
  obtain rfl := owner_unique L ho hz t.2.1 tr.1
  exact hx (((fibre_matching L ho t.2.1).unique tr.2 t.flip.2) ▸ ha)

/-- A pair of tips over corresponding centers has matching incidence with every center. -/
theorem center_iff (L : Laws G) (M : Laws H) (o : {x // Owner G x})
    {a : V} {b : W} (ha : G.Adj o.val a) (hb : H.Adj (e o).val b)
    (r : {x // Owner G x}) : G.Adj r.val a ↔ H.Adj (e r).val b := by
  constructor
  · intro h
    have eq : r = o := Subtype.ext (owner_unique L o.property r.property ha h)
    rw [eq]
    exact hb
  · intro h
    have eq : r = o := e.injective
      (Subtype.ext (owner_unique M (e o).property (e r).property hb h))
    rw [eq]
    exact ha

/-- Adjoin the two corresponding pairs. Closure makes both tips fresh
as soon as the first tip is outside the current domain. -/
private theorem forth_tip (L : Laws G) (M : Laws H) (sG : Sound G P)
    (tH : T3 H Q) {p : TipMatch e} {n : ℕ} (hp : p.Bounded n)
    (he : RespectsUpTo P Q e (n + 1)) (x : V) (tip : Tip G x) :
    ∃ q : TipMatch e, x ∈ q.left ∧ p ≤ q ∧ q.Bounded (n + 1) := by
  by_cases hx : x ∈ p.left
  · exact ⟨p, hx, le_rfl, hp.1.mono (Nat.le_succ _), hp.2.mono (Nat.le_succ _)⟩
  obtain ⟨z, y, hz, t⟩ := tip
  let o : {z // Owner G z} := ⟨z, hz⟩
  have hy := p.partner_fresh L hz t hx
  obtain ⟨u, v, tr, hu, hv, edges⟩ := p.realize L M sG hp.2 he tH o t hx hy
  let R (a : V) (b : W) := (a = x ∧ b = u) ∨ (a = y ∧ b = v) ∨ p.rel a b
  have dom : {a | ∃ b, R a b} = insert x (insert y p.left) := by
    ext a
    simp [R, left, exists_or]
  have ran : {b | ∃ a, R a b} = insert u (insert v p.right) := by
    ext b
    simp [R, right, exists_or]
  have fresh {a c : V} {b d : W} (ha : a ∉ p.left) (hb : b ∉ p.right) (h : p.rel c d) :
      a = c ↔ b = d :=
    iff_of_false (fun eq => ha ⟨d, eq.symm ▸ h⟩) (fun eq => hb ⟨c, eq.symm ▸ h⟩)
  refine ⟨⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨u, .inl ⟨rfl, rfl⟩⟩, fun _ _ h => .inr (.inr h), ?_⟩
  · rw [dom]
    exact (p.leftFin.insert y).insert x
  · rw [ran]
    exact (p.rightFin.insert v).insert u
  · rw [dom]
    exact closed_insert p.leftClosed hz t
  · rw [ran]
    exact closed_insert p.rightClosed (e o).property tr
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
    · exact center_iff L M o t.1 tr.1
    · exact center_iff L M o t.2.1 tr.2.1
    · exact p.centers h
  · rintro a b c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h')
    · exact ⟨iff_of_true rfl rfl, iff_of_false G.irrefl H.irrefl⟩
    · exact ⟨iff_of_false t.2.2.ne tr.2.2.ne, iff_of_true t.2.2 tr.2.2⟩
    · exact ⟨fresh hx hu h', (edges h').1⟩
    · exact ⟨iff_of_false t.2.2.ne' tr.2.2.ne', iff_of_true t.2.2.symm tr.2.2.symm⟩
    · exact ⟨iff_of_true rfl rfl, iff_of_false G.irrefl H.irrefl⟩
    · exact ⟨fresh hy hv h', (edges h').2⟩
    · exact ⟨eq_comm.trans ((fresh hx hu h).trans eq_comm),
        (G.adj_comm ..).trans ((edges h).1.trans (H.adj_comm ..))⟩
    · exact ⟨eq_comm.trans ((fresh hy hv h).trans eq_comm),
        (G.adj_comm ..).trans ((edges h).2.trans (H.adj_comm ..))⟩
    · exact p.pairs h h'
  · change Covered G {a | ∃ b, R a b} (n + 1) ∧ Covered H {b | ∃ a, R a b} (n + 1)
    rw [dom, ran]
    exact ⟨hp.1.insert_pair hz t, hp.2.insert_pair (e o).property tr⟩

/-- Include all specified center pairs as well as the individual matched tips. -/
def withCenters (p : TipMatch e) (x : V) (y : W) : Prop :=
  (∃ o : {x // Owner G x}, x = o.val ∧ y = (e o).val) ∨ p.rel x y

theorem withCenters_mono {p q : TipMatch e} (h : p ≤ q) {x y} (hxy : p.withCenters x y) :
    q.withCenters x y :=
  hxy.imp_right fun h' => h h'

private theorem Bounded.succ {p : TipMatch e} {n : ℕ} (hp : p.Bounded n) :
    p.Bounded (n + 1) :=
  ⟨hp.1.mono (Nat.le_succ _), hp.2.mono (Nat.le_succ _)⟩

/-- One graph move from the left adds at most one center carrying matched tips. -/
theorem forth (L : Laws G) (M : Laws H) (sG : Sound G P) (tH : T3 H Q)
    {p : TipMatch e} {n : ℕ} (hp : p.Bounded n) (he : RespectsUpTo P Q e (n + 1))
    (x : V) : ∃ q : TipMatch e, (∃ y, q.withCenters x y) ∧ p ≤ q ∧ q.Bounded (n + 1) := by
  by_cases hx : Owner G x
  · exact ⟨p, ⟨_, .inl ⟨⟨x, hx⟩, rfl, rfl⟩⟩, le_rfl, hp.succ⟩
  obtain ⟨q, ⟨y, h⟩, hq, hq'⟩ := forth_tip L M sG tH hp he x ((tip_iff L x).mpr hx)
  exact ⟨q, ⟨y, .inr h⟩, hq, hq'⟩

/-- One graph move from the right, with the same test bound. -/
theorem back (L : Laws G) (M : Laws H) (sH : Sound H Q) (tG : T3 G P)
    {p : TipMatch e} {n : ℕ} (hp : p.Bounded n) (he : RespectsUpTo P Q e (n + 1))
    (y : W) : ∃ q : TipMatch e, (∃ x, q.withCenters x y) ∧ p ≤ q ∧ q.Bounded (n + 1) := by
  by_cases hy : Owner H y
  · obtain ⟨o, ho⟩ := e.surjective ⟨y, hy⟩
    exact ⟨p, ⟨_, .inl ⟨o, rfl, congrArg Subtype.val ho.symm⟩⟩, le_rfl, hp.succ⟩
  have hf : p.flip.Bounded n := ⟨hp.2, hp.1⟩
  obtain ⟨q, ⟨x, h⟩, hq, hq'⟩ := forth_tip M L sH tG hf he.symm y ((tip_iff M y).mpr hy)
  exact ⟨q.flip, ⟨x, .inr h⟩, fun _ _ h => hq h, hq'.2, hq'.1⟩

/-- The combined correspondence is a partial isomorphism of graphs. -/
theorem withCenters_pairs (L : Laws G) (M : Laws H) {p : TipMatch e} {x y a b}
    (h : p.withCenters x y) (h' : p.withCenters a b) :
    (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b) := by
  have mixed (o : {x // Owner G x}) {a b} (h : p.rel a b) :
      (o.val = a ↔ (e o).val = b) ∧ (G.Adj o.val a ↔ H.Adj (e o).val b) := by
    have ha := (tip_iff L a).mp (p.tip_left ⟨_, h⟩)
    have hb := (tip_iff M b).mp (p.flip.tip_left ⟨_, h⟩)
    exact ⟨iff_of_false (fun eq => ha (eq ▸ o.property)) (fun eq => hb (eq ▸ (e o).property)),
      p.centers h o⟩
  rcases h with ⟨o, rfl, rfl⟩ | h <;> rcases h' with ⟨r, rfl, rfl⟩ | h'
  · refine ⟨?_, iff_of_false (owners_nonadjacent L o.property r.property)
      (owners_nonadjacent M (e o).property (e r).property)⟩
    exact ⟨fun eq => congrArg Subtype.val (congrArg e (Subtype.ext eq)),
      fun eq => congrArg Subtype.val (e.injective (Subtype.ext eq))⟩
  · exact mixed o h'
  · obtain ⟨eq, adj⟩ := mixed r h
    exact ⟨eq_comm.trans (eq.trans eq_comm), (G.adj_comm ..).trans (adj.trans (H.adj_comm ..))⟩
  · exact p.pairs h h'

/-- From any initial tip match over at most k centers, tests through size
k + r suffice for r moves. Every center remains paired according to e. -/
theorem moves (L : Laws G) (M : Laws H) (sG : Sound G P) (sH : Sound H Q)
    (tG : T3 G P) (tH : T3 H Q) {p : TipMatch e} {k r : ℕ}
    (hp : p.Bounded k) (he : RespectsUpTo P Q e (k + r)) :
    GraphMoves G H r p.withCenters := by
  induction r generalizing k p with
  | zero => exact fun _ _ _ _ h h' => withCenters_pairs L M h h'
  | succ r ih =>
    have now : RespectsUpTo P Q e (k + 1) := he.mono (by omega)
    have later : RespectsUpTo P Q e (k + 1 + r) := he.mono (by omega)
    constructor
    · intro x
      obtain ⟨q, ⟨y, h⟩, le, hq⟩ := forth L M sG tH hp now x
      exact ⟨y, q.withCenters, fun _ _ => withCenters_mono le, h, ih hq later⟩
    · intro y
      obtain ⟨q, ⟨x, h⟩, le, hq⟩ := back L M sH tG hp now y
      exact ⟨x, q.withCenters, fun _ _ => withCenters_mono le, h, ih hq later⟩

/-- Combine the union of the tip matches with the prescribed graph of `e`.
Two matched tips can always be compared at a common finite stage. -/
private theorem limit (L : Laws G) (M : Laws H) (c : ℕ → TipMatch e) (mono : Monotone c)
    (src : ∀ x, ∃ n y, (c n).withCenters x y)
    (dst : ∀ y, ∃ n x, (c n).withCenters x y) :
    ∃ F : G ≃g H, ∀ x (hx : Owner G x), F x = (e ⟨x, hx⟩).val := by
  let R (x : V) (y : W) := ∃ n, (c n).withCenters x y
  have total (x : V) : ∃ y, R x y := by
    obtain ⟨n, y, h⟩ := src x
    exact ⟨y, n, h⟩
  have onto (y : W) : ∃ x, R x y := by
    obtain ⟨n, x, h⟩ := dst y
    exact ⟨x, n, h⟩
  have pair {x y a b} (h : R x y) (h' : R a b) :
      (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b) := by
    obtain ⟨n, hn⟩ := h
    obtain ⟨m, hm⟩ := h'
    exact withCenters_pairs L M (withCenters_mono (mono (le_max_left n m)) hn)
      (withCenters_mono (mono (le_max_right n m)) hm)
  choose f hf using total
  have bij : Function.Bijective f := by
    refine ⟨fun x a => (pair (hf x) (hf a)).1.mpr, fun y => ?_⟩
    obtain ⟨x, h⟩ := onto y
    exact ⟨x, (pair (hf x) h).1.mp rfl⟩
  refine ⟨⟨Equiv.ofBijective f bij, fun {x a} => (pair (hf x) (hf a)).2.symm⟩, ?_⟩
  intro x hx
  exact (pair (hf x) (show R x (e ⟨x, hx⟩).val from ⟨0, .inl ⟨⟨x, hx⟩, rfl, rfl⟩⟩)).1.mp rfl

end TipMatch

/-- Agreement through size r lifts to r graph moves with the prescribed
center equivalence. No countability assumption is needed for finite play. -/
theorem lift_moves (L : Laws G) (M : Laws H) (sG : Sound G P) (sH : Sound H Q)
    (tG : T3 G P) (tH : T3 H Q) {r : ℕ} (he : RespectsUpTo P Q e r) :
    GraphMoves G H r (fun x y => ∃ o : {x // Owner G x}, x = o.val ∧ y = (e o).val) := by
  have start : (TipMatch.empty e).Bounded 0 := by
    constructor <;> exact ⟨∅, le_rfl, fun _ h => h.choose_spec.elim⟩
  have h := TipMatch.moves L M sG sH tG tH (r := r) start (by simpa using he)
  unfold TipMatch.withCenters at h
  simpa only [TipMatch.empty, or_false] using h

/-- Every isomorphism of the allowed tests on centers lifts to a graph
isomorphism of countable models, agreeing with the given map at every center. -/
theorem lift_iso [Countable V] [Countable W] (L : Laws G) (M : Laws H)
    (sG : Sound G P) (sH : Sound H Q) (tG : T3 G P) (tH : T3 H Q) (he : Respects P Q e) :
    ∃ F : G ≃g H, ∀ x (hx : Owner G x), F x = (e ⟨x, hx⟩).val := by
  let _ := Encodable.ofCountable (V ⊕ W)
  let D : V ⊕ W → Order.Cofinal (TipMatch e)
    | .inl x => ⟨{p | ∃ y, p.withCenters x y}, by
        intro p
        obtain ⟨n, hp⟩ := p.exists_bound
        obtain ⟨q, h, le, _⟩ := TipMatch.forth L M sG tH hp (he.upTo _) x
        exact ⟨q, h, le⟩⟩
    | .inr y => ⟨{p | ∃ x, p.withCenters x y}, by
        intro p
        obtain ⟨n, hp⟩ := p.exists_bound
        obtain ⟨q, h, le, _⟩ := TipMatch.back L M sH tG hp (he.upTo _) y
        exact ⟨q, h, le⟩⟩
  let start := TipMatch.empty e
  exact TipMatch.limit L M (Order.sequenceOfCofinals start D)
    (Order.sequenceOfCofinals.monotone _ _)
    (fun x => ⟨_, Order.sequenceOfCofinals.encode_mem start D (.inl x)⟩)
    (fun y => ⟨_, Order.sequenceOfCofinals.encode_mem start D (.inr y)⟩)

end VCSimpler.FO.TriangleGraph
