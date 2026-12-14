module

public import VCSimpler.FO.TriangleModel
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Basic.Countable.Basic
import Mathlib.Order.Ideal

/-! # Lifting an isomorphism of the centers

Match finite sets of tips closed under partners. A test involving a proposed
triangle pulls back to an actual pattern, so soundness licenses the request
in T3. Alternating requests exhaust both countable graphs. -/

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

theorem Respects.symm (he : Respects P Q e) : Respects Q P e.symm := by
  intro k hk d c h
  refine (he k hk c d ?_).symm
  intro i
  obtain ⟨hd, hi⟩ := h i
  let o := e.symm ⟨d i, hd⟩
  have hc : Owner G (c i) := hi ▸ o.property
  refine ⟨hc, ?_⟩
  have ho : (⟨c i, hc⟩ : {x // Owner G x}) = o := Subtype.ext hi.symm
  rw [ho]
  exact congrArg Subtype.val (e.apply_symm_apply _)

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

/-- A partial bijection of tips. The centers are already fixed by `e`. -/
private structure TipMatch (e : {x // Owner G x} ≃ {y // Owner H y}) where
  rel : V → W → Prop
  leftFin : {x | ∃ y, rel x y}.Finite
  rightFin : {y | ∃ x, rel x y}.Finite
  leftClosed : ClosedTips G {x | ∃ y, rel x y}
  rightClosed : ClosedTips H {y | ∃ x, rel x y}
  centers : ∀ {x y}, rel x y → ∀ o : {x // Owner G x}, G.Adj o.val x ↔ H.Adj (e o).val y
  pairs : ∀ {x y a b}, rel x y → rel a b → (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b)

namespace TipMatch

private def empty (e : {x // Owner G x} ≃ {y // Owner H y}) : TipMatch e where
  rel _ _ := False
  leftFin := by simp
  rightFin := by simp
  leftClosed _ h := h.choose_spec.elim
  rightClosed _ h := h.choose_spec.elim
  centers h := h.elim
  pairs h := h.elim

private instance : Preorder (TipMatch e) where
  le p q := ∀ ⦃x y⦄, p.rel x y → q.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ hp hq _ _ h := hq (hp h)

private def flip (p : TipMatch e) : TipMatch e.symm where
  rel y x := p.rel x y
  leftFin := p.rightFin
  rightFin := p.leftFin
  leftClosed := p.rightClosed
  rightClosed := p.leftClosed
  centers h o := by simpa using (p.centers h (e.symm o)).symm
  pairs h k := ⟨(p.pairs h k).1.symm, (p.pairs h k).2.symm⟩

private def left (p : TipMatch e) : Set V := {x | ∃ y, p.rel x y}
private def right (p : TipMatch e) : Set W := {y | ∃ x, p.rel x y}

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
private theorem allowed (p : TipMatch e) (sG : Sound G P) (he : Respects P Q e)
    (o : {x // Owner G x}) {x y : V} (t : Tri G o.val x y)
    (k : ℕ) (hk : 6 ≤ k) (i : Fin k) (d : Fin k → W)
    (test : NewTest H p.right (p.neighbors x) (p.neighbors y) (e o).val i d) :
    Q k d := by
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
  apply (he k hk (fun j => (c j).val) d (fun j => ⟨(c j).property, ec j⟩)).mp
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
private theorem realize (p : TipMatch e) (L : Laws G) (sG : Sound G P)
    (he : Respects P Q e) (tH : T3 H Q) (o : {x // Owner G x})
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
      dis foreign (p.allowed sG he o t)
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

private theorem center_iff (L : Laws G) (M : Laws H) (o : {x // Owner G x})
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
private theorem forth (L : Laws G) (M : Laws H) (sG : Sound G P)
    (he : Respects P Q e) (tH : T3 H Q) (p : TipMatch e) (x : V) (tip : Tip G x) :
    ∃ q : TipMatch e, x ∈ q.left ∧ p ≤ q := by
  by_cases hx : x ∈ p.left
  · exact ⟨p, hx, le_rfl⟩
  obtain ⟨z, y, hz, t⟩ := tip
  let o : {z // Owner G z} := ⟨z, hz⟩
  have hy := p.partner_fresh L hz t hx
  obtain ⟨u, v, tr, hu, hv, edges⟩ := p.realize L sG he tH o t hx hy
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
  refine ⟨⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨u, .inl ⟨rfl, rfl⟩⟩, fun _ _ h => .inr (.inr h)⟩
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

private theorem back (L : Laws G) (M : Laws H) (sH : Sound H Q)
    (he : Respects P Q e) (tG : T3 G P) (p : TipMatch e) (y : W) (tip : Tip H y) :
    ∃ q : TipMatch e, y ∈ q.right ∧ p ≤ q := by
  obtain ⟨q, hy, hq⟩ := forth M L sH he.symm tG p.flip y tip
  exact ⟨q.flip, hy, fun _ _ h => hq h⟩

/-- Combine the union of the tip matches with the prescribed graph of `e`.
Two matched tips can always be compared at a common finite stage. -/
private theorem limit (L : Laws G) (M : Laws H) (c : ℕ → TipMatch e) (mono : Monotone c)
    (src : ∀ x, Tip G x → ∃ n, x ∈ (c n).left)
    (dst : ∀ y, Tip H y → ∃ n, y ∈ (c n).right) :
    ∃ F : G ≃g H, ∀ x (hx : Owner G x), F x = (e ⟨x, hx⟩).val := by
  let R (x : V) (y : W) :=
    (∃ o : {x // Owner G x}, x = o.val ∧ y = (e o).val) ∨ ∃ n, (c n).rel x y
  have total (x : V) : ∃ y, R x y := by
    by_cases hx : Owner G x
    · exact ⟨_, .inl ⟨⟨x, hx⟩, rfl, rfl⟩⟩
    obtain ⟨n, y, h⟩ := src x ((tip_iff L x).mpr hx)
    exact ⟨y, .inr ⟨n, h⟩⟩
  have onto (y : W) : ∃ x, R x y := by
    by_cases hy : Owner H y
    · obtain ⟨o, ho⟩ := e.surjective ⟨y, hy⟩
      exact ⟨_, .inl ⟨o, rfl, congrArg Subtype.val ho.symm⟩⟩
    obtain ⟨n, x, h⟩ := dst y ((tip_iff M y).mpr hy)
    exact ⟨x, .inr ⟨n, h⟩⟩
  have mixed (o : {x // Owner G x}) {a b n} (h : (c n).rel a b) :
      (o.val = a ↔ (e o).val = b) ∧ (G.Adj o.val a ↔ H.Adj (e o).val b) := by
    have ha := (tip_iff L a).mp ((c n).tip_left ⟨_, h⟩)
    have hb := (tip_iff M b).mp ((c n).flip.tip_left ⟨_, h⟩)
    exact ⟨iff_of_false (fun eq => ha (eq ▸ o.property)) (fun eq => hb (eq ▸ (e o).property)),
      (c n).centers h o⟩
  have pair {x y a b} (h : R x y) (h' : R a b) :
      (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b) := by
    rcases h with ⟨o, rfl, rfl⟩ | ⟨n, h⟩ <;> rcases h' with ⟨r, rfl, rfl⟩ | ⟨m, h'⟩
    · refine ⟨?_, iff_of_false (owners_nonadjacent L o.property r.property)
        (owners_nonadjacent M (e o).property (e r).property)⟩
      exact ⟨fun eq => congrArg Subtype.val (congrArg e (Subtype.ext eq)),
        fun eq => congrArg Subtype.val (e.injective (Subtype.ext eq))⟩
    · exact mixed o h'
    · obtain ⟨eq, adj⟩ := mixed r h
      exact ⟨eq_comm.trans (eq.trans eq_comm), (G.adj_comm ..).trans (adj.trans (H.adj_comm ..))⟩
    · exact (c (max n m)).pairs (mono (le_max_left n m) h) (mono (le_max_right n m) h')
  choose f hf using total
  have bij : Function.Bijective f := by
    refine ⟨fun x a => (pair (hf x) (hf a)).1.mpr, fun y => ?_⟩
    obtain ⟨x, h⟩ := onto y
    exact ⟨x, (pair (hf x) h).1.mp rfl⟩
  refine ⟨⟨Equiv.ofBijective f bij, fun {x a} => (pair (hf x) (hf a)).2.symm⟩, ?_⟩
  intro x hx
  exact (pair (hf x) (show R x (e ⟨x, hx⟩).val from .inl ⟨⟨x, hx⟩, rfl, rfl⟩)).1.mp rfl

end TipMatch

/-- Every isomorphism of the allowed tests on centers lifts to a graph
isomorphism of countable models, agreeing with the given map at every center. -/
theorem lift_iso [Countable V] [Countable W] (L : Laws G) (M : Laws H)
    (sG : Sound G P) (sH : Sound H Q) (tG : T3 G P) (tH : T3 H Q) (he : Respects P Q e) :
    ∃ F : G ≃g H, ∀ x (hx : Owner G x), F x = (e ⟨x, hx⟩).val := by
  let _ := Encodable.ofCountable ({x // Tip G x} ⊕ {y // Tip H y})
  let D : {x // Tip G x} ⊕ {y // Tip H y} → Order.Cofinal (TipMatch e)
    | .inl x => ⟨{p | x.val ∈ p.left}, fun p => TipMatch.forth L M sG he tH p x.val x.property⟩
    | .inr y => ⟨{p | y.val ∈ p.right}, fun p => TipMatch.back L M sH he tG p y.val y.property⟩
  let start := TipMatch.empty e
  exact TipMatch.limit L M (Order.sequenceOfCofinals start D)
    (Order.sequenceOfCofinals.monotone _ _)
    (fun x hx => ⟨_, Order.sequenceOfCofinals.encode_mem start D (.inl ⟨x, hx⟩)⟩)
    (fun y hy => ⟨_, Order.sequenceOfCofinals.encode_mem start D (.inr ⟨y, hy⟩)⟩)

end VCSimpler.FO.TriangleGraph
