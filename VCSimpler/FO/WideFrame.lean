module

public import VCSimpler.FO.TrianglePresentation

/-! # Triangle frames with arbitrary pair indices

Each index labels a pair of tips at a specified center. Two distinct pairs at each
center suffice to recognize the owners. Only the attachment lemma uses levels.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

abbrev Dot (I : Type) := I × Bool
abbrev Vertex (X I : Type) := X ⊕ Dot I

variable {X I : Type}

def mate (a : Dot I) : Dot I := (a.1, !a.2)

/-- Every center has at least two distinct pairs of tips. -/
def Rich (o : I → X) : Prop := ∀ x, ∃ i j, o i = x ∧ o j = x ∧ i ≠ j

def adj (o : I → X) (R : SimpleGraph (Dot I)) : Vertex X I → Vertex X I → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr a => o a.1 = x
  | .inr a, .inl x => o a.1 = x
  | .inr a, .inr b => R.Adj a b

def graph (o : I → X) (R : SimpleGraph (Dot I)) : SimpleGraph (Vertex X I) where
  Adj := adj o R
  symm := by
    constructor
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact (show R.Adj a b from h).symm
  loopless := ⟨by
    rintro (x | a)
    · exact id
    · exact R.irrefl⟩

structure Basic (o : I → X) (R : SimpleGraph (Dot I)) : Prop where
  pair : ∀ a, R.Adj a (mate a)
  same : ∀ a b : Dot I, o a.1 = o b.1 → R.Adj a b → b = mate a
  free : ∀ a b c, ¬ Tri R a b c

variable {o : I → X} {R : SimpleGraph (Dot I)}

theorem Basic.placed (h : Basic o R) (a : Dot I) :
    Tri (graph o R) (.inl (o a.1)) (.inr a) (.inr (mate a)) :=
  ⟨rfl, rfl, h.pair a⟩

private theorem Basic.center_pair (h : Basic o R) {x : X} {a : Dot I} {y : Vertex X I}
    (t : Tri (graph o R) (.inl x) (.inr a) y) :
    x = o a.1 ∧ y = .inr (mate a) := by
  have ha : o a.1 = x := t.1
  rcases y with z | b
  · exact False.elim t.2.1
  have hb : o b.1 = x := t.2.1
  exact ⟨ha.symm, congrArg Sum.inr (h.same a b (ha.trans hb.symm) t.2.2)⟩

/-- The other two vertices of a triangle through a tip are forced up to order. -/
private theorem Basic.tip_pair (h : Basic o R) {a : Dot I} {x y : Vertex X I}
    (t : Tri (graph o R) (.inr a) x y) :
    (x = .inl (o a.1) ∧ y = .inr (mate a)) ∨
    (x = .inr (mate a) ∧ y = .inl (o a.1)) := by
  rcases x with u | b
  · obtain ⟨rfl, rfl⟩ := h.center_pair t.swap
    exact .inl ⟨rfl, rfl⟩
  rcases y with u | c
  · obtain ⟨rfl, e⟩ := h.center_pair t.flip.swap
    exact .inr ⟨e, rfl⟩
  exact (h.free a b c t).elim

theorem Basic.owner (h : Basic o R) (rich : Rich o) (v : Vertex X I) :
    Owner (graph o R) v ↔ ∃ x, v = .inl x := by
  constructor
  · rintro ⟨a, b, c, d, t, s, ca, cb⟩
    rcases v with x | p
    · exact ⟨x, rfl⟩
    rcases h.tip_pair t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h.tip_pair s with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  · rintro ⟨x, rfl⟩
    obtain ⟨i, j, hi, hj, ne⟩ := rich x
    refine ⟨.inr (i, false), .inr (mate (i, false)), .inr (j, false),
      .inr (mate (j, false)), ?_, ?_, ?_, ?_⟩
    · rw [← hi]
      exact h.placed _
    · rw [← hj]
      exact h.placed _
    · exact fun e => ne.symm (congrArg Prod.fst (Sum.inr.inj e))
    · exact fun e => ne.symm (congrArg Prod.fst (Sum.inr.inj e))

theorem Basic.tri (h : Basic o R) (rich : Rich o) {v x y : Vertex X I}
    (hv : Owner (graph o R) v) (t : Tri (graph o R) v x y) :
    ∃ a : Dot I, v = .inl (o a.1) ∧ x = .inr a ∧ y = .inr (mate a) := by
  obtain ⟨z, rfl⟩ := (h.owner rich v).mp hv
  rcases x with u | a
  · exact False.elim t.1
  obtain ⟨rfl, e⟩ := h.center_pair t
  exact ⟨a, rfl, rfl, e⟩

theorem Basic.laws (h : Basic o R) (rich : Rich o) : Laws (graph o R) where
  cover := by
    rintro (x | a)
    · obtain ⟨i, _, hi, _⟩ := rich x
      rw [← hi]
      exact ⟨_, _, h.placed (i, false)⟩
    · exact ⟨_, _, (h.placed a).swap⟩
  unique := by
    intro x y z t
    rw [h.owner rich x, h.owner rich y, h.owner rich z]
    constructor
    · rcases x with u | a
      · exact .inl ⟨u, rfl⟩
      rcases h.tip_pair t with ⟨e, _⟩ | ⟨_, e⟩
      · exact .inr (.inl ⟨_, e⟩)
      · exact .inr (.inr ⟨_, e⟩)
    · rintro ⟨u, rfl⟩ ⟨v, rfl⟩
      exact t.1
  incident := by
    intro v x hv e
    obtain ⟨z, rfl⟩ := (h.owner rich v).mp hv
    rcases x with u | a
    · exact False.elim e
    have eq : o a.1 = z := e
    rw [← eq]
    exact ⟨_, h.placed a⟩

open scoped Classical in
/-- Replace the edges from pair `n` to other pairs, keeping its internal edge. -/
noncomputable def put (R : SimpleGraph (Dot I)) (n : I) (A B : Set (Dot I)) :
    SimpleGraph (Dot I) where
  Adj a b :=
    if a.1 = n then
      if b.1 = n then R.Adj a b else b ∈ (if a.2 then B else A)
    else if b.1 = n then a ∈ (if b.2 then B else A) else R.Adj a b
  symm := ⟨by
    intro a b
    by_cases ha : a.1 = n <;> by_cases hb : b.1 = n <;>
      simp [ha, hb, SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro a
    by_cases ha : a.1 = n <;> simp [ha]⟩

theorem put_out {n : I} {A B : Set (Dot I)} (a b : Dot I) (ha : a.1 ≠ n) (hb : b.1 ≠ n) :
    ((put R n A B).Adj a b ↔ R.Adj a b) := by
  simp [put, ha, hb]

theorem put_row {n : I} {A B : Set (Dot I)} (a : Dot I) (ha : a.1 ≠ n) :
    ((put R n A B).Adj (n, false) a ↔ a ∈ A) ∧ ((put R n A B).Adj (n, true) a ↔ a ∈ B) := by
  simp [put, ha]

theorem basic_put {n : I} {A B : Set (Dot I)} (h : Basic o R) (ia : Independent R A)
    (ib : Independent R B) (dis : Disjoint A B) (foreign : ∀ a ∈ A ∪ B, o a.1 ≠ o n) :
    Basic o (put R n A B) := by
  have row {a b : Dot I} (ha : a.1 = n) (hb : b.1 ≠ n) (e : (put R n A B).Adj a b) :
      b ∈ (if a.2 then B else A) := by
    simpa [put, ha, hb] using e
  have different {a b : Dot I} (ha : a.1 = n) (hb : b.1 ≠ n) (e : (put R n A B).Adj a b) :
      o b.1 ≠ o a.1 := by
    rw [ha]
    apply foreign
    have mem := row ha hb e
    split at mem
    · exact .inr mem
    · exact .inl mem
  have same (a b : Dot I) (eq : o a.1 = o b.1) (e : (put R n A B).Adj a b) : b = mate a := by
    apply h.same a b eq
    by_cases ha : a.1 = n <;> by_cases hb : b.1 = n
    · simpa [put, ha, hb] using e
    · exact (different ha hb e eq.symm).elim
    · exact (different hb ha e.symm eq).elim
    · exact (put_out a b ha hb).mp e
  refine ⟨?_, same, ?_⟩
  · intro a
    by_cases ha : a.1 = n <;> simpa [put, mate, ha] using h.pair a
  -- Orient a triangle meeting both sides so its first edge leaves pair n.
  have mixed {a b c : Dot I} (ha : a.1 = n) (hb : b.1 ≠ n) (t : Tri (put R n A B) a b c) :
      False := by
    have ab := row ha hb t.1
    by_cases hc : c.1 = n
    · have eq : c = mate a := same a c (by rw [ha, hc]) t.2.1
      subst c
      have cb := row (a := mate a) ha hb t.2.2.symm
      cases bit : a.2 <;> simp [mate, bit] at ab cb
      · exact Set.disjoint_left.mp dis ab cb
      · exact Set.disjoint_left.mp dis cb ab
    · have ind : Independent R (if a.2 then B else A) := by split <;> assumption
      exact ind ab (row ha hc t.2.1) ((put_out b c hb hc).mp t.2.2)
  intro a b c t
  by_cases ha : a.1 = n
  · by_cases hb : b.1 = n
    · by_cases hc : c.1 = n
      · apply h.free a b c
        simpa [Tri, put, ha, hb, hc] using t
      · exact mixed ha hc t.flip
    · exact mixed ha hb t
  · by_cases hb : b.1 = n
    · exact mixed hb ha t.swap
    by_cases hc : c.1 = n
    · exact mixed hc ha t.flip.swap
    apply h.free a b c
    simpa [Tri, put, ha, hb, hc] using t

open TrianglePattern

variable {S L : SimpleGraph (Dot I)}
  {D A B : Set (Vertex X I)} {n : I} {s : Prop}

private theorem attach_flip {x y : Vertex X I} (h : Links s A B x y) :
    Links s B A x y := by
  by_cases hs : s <;> simp only [Links, hs, ↓reduceIte] at h ⊢ <;> tauto

private theorem attach_nonblank {x y : Vertex X I} (sa : A ⊆ D) (sb : B ⊆ D)
    (h : Links s A B x y) : x ∈ D ∨ y ∈ D := by
  have someEdge : (x ∈ A ∨ x ∈ B) ∨ (y ∈ A ∨ y ∈ B) := by
    unfold Links at h
    split at h <;> tauto
  have sub : A ∪ B ⊆ D := Set.union_subset sa sb
  exact someEdge.imp (fun h => sub h) (fun h => sub h)

private theorem attach_transfer {a b : Dot I}
    (same : ∀ x y : Dot I, x.1 = a.1 → y.1 = b.1 → (S.Adj x y ↔ R.Adj x y))
    (h : Links s {z | (graph o S).Adj (.inr a) z} {z | (graph o S).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b))) :
    Links s {z | (graph o R).Adj (.inr a) z} {z | (graph o R).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b)) := by
  simp only [Links, Set.mem_ofPred_eq, graph, adj, same a b rfl rfl,
    same a (mate b) rfl rfl, same (mate a) b rfl rfl,
    same (mate a) (mate b) rfl rfl] at h ⊢
  exact h

private theorem attach_row {a b : Dot I} (ha : a.1 = n) (hb : b.1 ≠ n)
    (row : ∀ x : Dot I, x.1 ≠ n → (S.Adj (n, false) x ↔ Sum.inr x ∈ A) ∧
      (S.Adj (n, true) x ↔ Sum.inr x ∈ B))
    (h : Links s {z | (graph o S).Adj (.inr a) z} {z | (graph o S).Adj (.inr (mate a)) z}
      (.inr b) (.inr (mate b))) :
    Links s A B (.inr b) (.inr (mate b)) := by
  obtain ⟨m, t⟩ := a
  change m = n at ha
  subst m
  have e : (mate b).1 ≠ n := hb
  cases t
  · simpa only [Links, Set.mem_ofPred_eq, graph, adj, show mate (n, false) = (n, true) from rfl,
      (row b hb).1, (row b hb).2, (row (mate b) e).1, (row (mate b) e).2] using h
  · apply attach_flip
    simpa only [Links, Set.mem_ofPred_eq, graph, adj, show mate (n, true) = (n, false) from rfl,
      (row b hb).1, (row b hb).2, (row (mate b) e).1, (row (mate b) e).2] using h

private theorem attach_closed (hl : Basic o L) (rich : Rich o)
    (closed : ClosedTips (graph o L) D) (a : Dot I) (ha : Sum.inr a ∈ D) :
    Sum.inr (mate a) ∈ D := by
  obtain ⟨v, y, hv, t, hy⟩ := closed _ ha
  obtain ⟨b, _, e, rfl⟩ := hl.tri rich hv t
  exact (Sum.inr.inj e).symm ▸ hy

/-- Tests missing pair `n` are inherited. Every other test uses a link from `n`
to each remaining pair, so all of those pairs belong to the request at earlier levels. -/
theorem sound_attach {P : Tests (Vertex X I)} {level : I → ℕ}
    (rich : Rich o) (hr : Basic o R) (hs : Basic o S)
    (hl : Basic o L) (old : Sound (graph o R) P)
    (out : ∀ a b : Dot I, a.1 ≠ n → b.1 ≠ n → (S.Adj a b ↔ R.Adj a b))
    (same : ∀ a b : Dot I, level a.1 < level n → level b.1 < level n → (S.Adj a b ↔ L.Adj a b))
    (row : ∀ a : Dot I, a.1 ≠ n → (S.Adj (n, false) a ↔ Sum.inr a ∈ A) ∧
      (S.Adj (n, true) a ↔ Sum.inr a ∈ B))
    (early : ∀ a : Dot I, Sum.inr a ∈ D → level a.1 < level n)
    (closed : ClosedTips (graph o L) D) (sa : A ⊆ D) (sb : B ⊆ D)
    (ok : ∀ k, 6 ≤ k → ∀ i c, NewTest (graph o L) D A B (.inl (o n)) (k := k) i c → P k c) :
    Sound (graph o S) P := by
  intro k hk c a b pat
  obtain ⟨inj, triangles, links⟩ := pat
  choose d hc ha hb using fun i => hs.tri rich (triangles i).1 (triangles i).2
  have placed {T : SimpleGraph (Dot I)} (ht : Basic o T) (j : Fin k) :
      Owner (graph o T) (c j) ∧ Tri (graph o T) (c j) (a j) (b j) := by
    rw [hc j, ha j, hb j]
    exact ⟨(ht.owner rich _).mpr ⟨_, rfl⟩, ht.placed (d j)⟩
  have transfer {T : SimpleGraph (Dot I)} (j l : Fin k) (ne : j ≠ l)
      (eq : ∀ x y : Dot I, x.1 = (d j).1 → y.1 = (d l).1 → (S.Adj x y ↔ T.Adj x y)) :
      Links (Single j l) {z | (graph o T).Adj (a j) z} {z | (graph o T).Adj (b j) z}
        (a l) (b l) := by
    have h := links j l ne
    rw [ha j, hb j, ha l, hb l] at h ⊢
    exact attach_transfer eq h
  by_cases used : ∃ i, (d i).1 = n
  · obtain ⟨i, hi⟩ := used
    have requested (j : Fin k) (ne : j ≠ i) :
        a j ∈ D ∧ b j ∈ D ∧ Links (Single i j) A B (a j) (b j) := by
      have other : (d j).1 ≠ n := by
        intro hj
        exact ne (inj (by rw [hc j, hc i, hj, hi]))
      have h := links i j ne.symm
      rw [ha i, hb i, ha j, hb j] at h
      rw [ha j, hb j]
      have r := attach_row hi other row h
      have mem : Sum.inr (d j) ∈ D := by
        rcases attach_nonblank sa sb r with left | right
        · exact left
        · simpa [mate] using attach_closed hl rich closed _ right
      exact ⟨mem, attach_closed hl rich closed _ mem, r⟩
    refine ok k hk i c ⟨inj, by rw [hc i, hi], a, b, ?_, ?_⟩
    · intro j ne
      obtain ⟨ma, mb, link⟩ := requested j ne
      exact ⟨ma, mb, (placed hl j).1, (placed hl j).2, link⟩
    · intro j l hj hl' ne
      have lt (u : Fin k) (hu : u ≠ i) : level (d u).1 < level n :=
        early _ ((ha u) ▸ (requested u hu).1)
      exact transfer j l ne fun x y hx hy => same x y (hx ▸ lt j hj) (hy ▸ lt l hl')
  · have away (i : Fin k) : (d i).1 ≠ n := fun h => used ⟨i, h⟩
    refine old k hk c a b ⟨inj, placed hr, ?_⟩
    exact fun j l ne => transfer j l ne fun x y hx hy => out x y (hx ▸ away j) (hy ▸ away l)

end VCSimpler.FO.TriangleGraph.Wide
