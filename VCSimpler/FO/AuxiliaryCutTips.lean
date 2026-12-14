module

public import VCSimpler.FO.AuxiliaryCutLift

/-! # Two-tip extension over partial center maps, adapting TriangleIsomorphism -/

@[expose] public section

namespace VCSimpler.FO

namespace TriangleGraph.CutLift

open TrianglePattern

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {P : Tests V} {Q : Tests W}

abbrev Center (G : SimpleGraph V) := {x // Owner G x}

structure Compatible (P : Tests V) (Q : Tests W) (R : Center G → Center H → Prop) : Prop where
  pair : ∀ ⦃a b c d⦄, R a b → R c d → (a = c ↔ b = d)
  tests : ∀ k (a : Fin k → Center G) (b : Fin k → Center H), (∀ i, R (a i) (b i)) →
    (P k (Subtype.val ∘ a) ↔ Q k (Subtype.val ∘ b))

variable {R : Center G → Center H → Prop}

theorem Compatible.flip (h : Compatible P Q R) : Compatible Q P (Function.swap R) :=
  ⟨fun _ _ _ _ a b => (h.pair a b).symm,fun _ a b r => (h.tests _ b a r).symm⟩

structure Tips (R : Center G → Center H → Prop) where
  rel : V → W → Prop
  leftFin : {x | ∃ y, rel x y}.Finite
  rightFin : {y | ∃ x, rel x y}.Finite
  leftClosed : ClosedTips G {x | ∃ y, rel x y}
  rightClosed : ClosedTips H {y | ∃ x, rel x y}
  over : ∀ {x y}, rel x y → ∃ a b, R a b ∧ G.Adj a.val x ∧ H.Adj b.val y
  pairs : ∀ {x y a b}, rel x y → rel a b → (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b)

namespace Tips

def empty (R : Center G → Center H → Prop) : Tips R where
  rel _ _ := False
  leftFin := by simp
  rightFin := by simp
  leftClosed _ h := h.choose_spec.elim
  rightClosed _ h := h.choose_spec.elim
  over h := h.elim
  pairs h := h.elim

def flip (p : Tips R) : Tips (Function.swap R) where
  rel y x := p.rel x y
  leftFin := p.rightFin
  rightFin := p.leftFin
  leftClosed := p.rightClosed
  rightClosed := p.leftClosed
  over h := by
    obtain ⟨a,b,r,u,v⟩ := p.over h
    exact ⟨b,a,r,v,u⟩
  pairs h k := ⟨(p.pairs h k).1.symm, (p.pairs h k).2.symm⟩

def left (p : Tips R) : Set V := {x | ∃ y, p.rel x y}
def right (p : Tips R) : Set W := {y | ∃ x, p.rel x y}

def grow (p : Tips R) {S : Center G → Center H → Prop} (le : R ≤ S) : Tips S where
  rel := p.rel
  leftFin := p.leftFin
  rightFin := p.rightFin
  leftClosed := p.leftClosed
  rightClosed := p.rightClosed
  over h := by
    obtain ⟨a,b,r,u,v⟩ := p.over h
    exact ⟨a,b,le _ _ r,u,v⟩
  pairs := p.pairs

theorem centers (p : Tips R) (L : Laws G) (M : Laws H) (he : Compatible P Q R)
    {x y a b} (h : p.rel x y) (ab : R a b) : G.Adj a.val x ↔ H.Adj b.val y := by
  obtain ⟨c,d,cd,hx,hy⟩ := p.over h
  constructor
  · intro ax
    rw [(he.pair ab cd).mp (Subtype.ext (owner_unique L c.property a.property hx ax))]
    exact hy
  · intro by'
    rw [(he.pair ab cd).mpr (Subtype.ext (owner_unique M d.property b.property hy by'))]
    exact hx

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

/-- The old neighbors to request for the image of a new tip. -/
private def neighbors (p : Tips R) (x : V) : Set W :=
  {y | ∃ a, p.rel a y ∧ G.Adj x a}

private theorem mem_neighbors (p : Tips R) {a : V} {b : W} (h : p.rel a b) (x : V) :
    G.Adj x a ↔ b ∈ p.neighbors x := by
  refine ⟨fun ha => ⟨a, h, ha⟩, ?_⟩
  rintro ⟨u, hu, hx⟩
  exact ((p.pairs hu h).1.mpr rfl) ▸ hx

/-- Pull the old triangles back along the match. At the distinguished
position use the actual source triangle whose neighbors we requested. -/
private theorem allowed (p : Tips R) (L : Laws G) (M : Laws H) (sG : Sound G P)
    (he : Compatible P Q R) {o : Center G} {z : Center H} (oz : R o z)
    {x y : V} (t : Tri G o.val x y)
    (k : ℕ) (hk : 6 ≤ k) (i : Fin k) (d : Fin k → W)
    (test : NewTest H p.right (p.neighbors x) (p.neighbors y) z.val i d) :
    Q k d := by
  obtain ⟨inj, hi, a, b, old, links⟩ := test
  have owners (j) : Owner H (d j) := by
    by_cases hj : j = i
    · rw [hj, hi]
      exact z.property
    exact (old j hj).2.2.1
  let w (j) : Center H := ⟨d j,owners j⟩
  have wi : w i = z := Subtype.ext hi
  have pullOwner (j) : ∃ c, R c (w j) := by
    by_cases hj : j = i
    · rw [hj,wi]; exact ⟨o,oz⟩
    obtain ⟨⟨u,hu⟩,_,hd,tr,_⟩ := old j hj
    obtain ⟨r,s,rs,_,hs⟩ := p.over hu
    have eq : w j = s := Subtype.ext (owner_unique M s.property hd hs tr.1)
    exact ⟨r,eq.symm ▸ rs⟩
  choose c hc using pullOwner
  have ci : c i = o := (he.pair (hc i) oz).mpr wi
  have pull (j) : ∃ u v, Tri G (c j).val u v ∧
      (j = i → u = x ∧ v = y) ∧ (j ≠ i → p.rel u (a j) ∧ p.rel v (b j)) := by
    by_cases hj : j = i
    · exact ⟨x, y, by rw [hj, ci]; exact t, fun _ => ⟨rfl, rfl⟩, fun hn => (hn hj).elim⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, _, tr, _⟩ := old j hj
    refine ⟨u, v, ⟨(p.centers L M he hu (hc j)).mpr ?_, (p.centers L M he hv (hc j)).mpr ?_,
      (p.pairs hu hv).2.mpr tr.2.2⟩, fun h => (hj h).elim, fun _ => ⟨hu, hv⟩⟩
    · exact tr.1
    · exact tr.2.1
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
  apply (he.tests k c w hc).mp
  refine sG k hk _ u v ⟨?_, fun j => ⟨(c j).property, tr j⟩, ?_⟩
  · intro j l h
    exact inj (congrArg Subtype.val ((he.pair (hc j) (hc l)).mp (Subtype.ext h)))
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

private theorem tip_left (p : Tips R) {x : V} (hx : x ∈ p.left) : Tip G x := by
  obtain ⟨o, y, ho, t, _⟩ := p.leftClosed x hx
  exact ⟨o, y, ho, t⟩

private theorem neighbors_indep (p : Tips R) (L : Laws G) {x : V} (hx : Tip G x) :
    Independent H (p.neighbors x) := by
  rintro _ ⟨a, ha, ea⟩ _ ⟨b, hb, eb⟩ h
  exact tips_triangle_free L hx (p.tip_left ⟨_, ha⟩) (p.tip_left ⟨_, hb⟩)
    ⟨ea, eb, (p.pairs ha hb).2.mpr h⟩

private theorem neighbors_foreign (p : Tips R) (L : Laws G) (M : Laws H) (he : Compatible P Q R)
    {o : Center G} {z : Center H} (oz : R o z)
    {x y : V} (t : Tri G o.val x y) (hy : y ∉ p.left) {b : W}
    (hb : b ∈ p.neighbors x) : ¬ H.Adj z.val b := by
  obtain ⟨a, ha, ea⟩ := hb
  intro h
  exact same_owner_blank L o.property t ((p.centers L M he ha oz).mpr h)
    (fun eq => hy (eq ▸ (show a ∈ p.left from ⟨_, ha⟩))) ea

/-- Request the two new tips with exactly the source incidences. -/
private theorem realize (p : Tips R) (L : Laws G) (M : Laws H) (sG : Sound G P)
    (he : Compatible P Q R)
    (tH : T3 H Q) {o : Center G} {z : Center H} (oz : R o z)
    {x y : V} (t : Tri G o.val x y) (hx : x ∉ p.left) (hy : y ∉ p.left) :
    ∃ u v, Tri H z.val u v ∧ u ∉ p.right ∧ v ∉ p.right ∧
      ∀ ⦃a b⦄, p.rel a b → (G.Adj x a ↔ H.Adj u b) ∧ (G.Adj y a ↔ H.Adj v b) := by
  have sub (z : V) : p.neighbors z ⊆ p.right := by
    rintro _ ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  have dis : Disjoint (p.neighbors x) (p.neighbors y) := by
    apply Set.disjoint_left.mpr
    rintro b ⟨a, ha, ea⟩ hb
    exact cross_matching L o.property t (p.tip_left ⟨b, ha⟩)
      ⟨ea.symm, ((p.mem_neighbors ha y).mpr hb).symm⟩
  have foreign : ∀ b ∈ p.neighbors x ∪ p.neighbors y, ¬ H.Adj z.val b := by
    rintro b (h | h)
    · exact p.neighbors_foreign L M he oz t hy h
    · exact p.neighbors_foreign L M he oz t.flip hx h
  obtain ⟨u, v, tr, hu, hv, edges⟩ :=
    tH _ z.property p.right _ _ p.rightFin p.rightClosed (sub x) (sub y)
      (p.neighbors_indep L ⟨_, _, o.property, t⟩)
      (p.neighbors_indep L ⟨_, _, o.property, t.flip⟩)
      dis foreign (p.allowed L M sG he oz t)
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

private theorem partner_fresh (p : Tips R) (L : Laws G) {o x y : V}
    (ho : Owner G o) (t : Tri G o x y) (hx : x ∉ p.left) : y ∉ p.left := by
  intro hy
  obtain ⟨z, a, hz, tr, ha⟩ := p.leftClosed y hy
  obtain rfl := owner_unique L ho hz t.2.1 tr.1
  exact hx (((fibre_matching L ho t.2.1).unique tr.2 t.flip.2) ▸ ha)


theorem add (p : Tips R) (L : Laws G) (M : Laws H) (sG : Sound G P) (tH : T3 H Q)
    (he : Compatible P Q R) {o : Center G} {z : Center H} (oz : R o z)
    {x y : V} (t : Tri G o.val x y) :
    ∃ q : Tips R, x ∈ q.left ∧ p.rel ≤ q.rel := by
  by_cases hx : x ∈ p.left
  · exact ⟨p,hx,le_rfl⟩
  have hz := o.property
  have hy := p.partner_fresh L hz t hx
  obtain ⟨u,v,tr,hu,hv,edges⟩ := p.realize L M sG he tH oz t hx hy
  let T (a : V) (b : W) := (a = x ∧ b = u) ∨ (a = y ∧ b = v) ∨ p.rel a b
  have dom : {a | ∃ b, T a b} = insert x (insert y p.left) := by
    ext a
    simp [T, left, exists_or]
  have ran : {b | ∃ a, T a b} = insert u (insert v p.right) := by
    ext b
    simp [T, right, exists_or]
  have fresh {a c : V} {b d : W} (ha : a ∉ p.left) (hb : b ∉ p.right) (h : p.rel c d) :
      a = c ↔ b = d :=
    iff_of_false (fun eq => ha ⟨d, eq.symm ▸ h⟩) (fun eq => hb ⟨c, eq.symm ▸ h⟩)
  refine ⟨⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨u, .inl ⟨rfl, rfl⟩⟩, fun _ _ h => .inr (.inr h)⟩
  · rw [dom]
    exact (p.leftFin.insert y).insert x
  · rw [ran]
    exact (p.rightFin.insert v).insert u
  · rw [dom]
    exact closed_insert p.leftClosed hz t
  · rw [ran]
    exact closed_insert p.rightClosed z.property tr
  · rintro a b (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | h)
    · exact ⟨o,z,oz,t.1,tr.1⟩
    · exact ⟨o,z,oz,t.2.1,tr.2.1⟩
    · exact p.over h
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

def combined (p : Tips R) (x : V) (y : W) : Prop :=
  (∃ a b, R a b ∧ a.val = x ∧ b.val = y) ∨ p.rel x y

theorem combined_flip (p : Tips R) {x y} : p.flip.combined y x ↔ p.combined x y := by
  refine or_congr ?_ Iff.rfl
  exact ⟨fun ⟨b,a,r,u,v⟩ => ⟨a,b,r,v,u⟩,fun ⟨a,b,r,u,v⟩ => ⟨b,a,r,v,u⟩⟩

theorem atomic (p : Tips R) (L : Laws G) (M : Laws H) (he : Compatible P Q R)
    {x y a b} (h : p.combined x y) (k : p.combined a b) :
    (x = a ↔ y = b) ∧ (G.Adj x a ↔ H.Adj y b) := by
  have mixed {o z a b} (r : R o z) (t : p.rel a b) :
      (o.val = a ↔ z.val = b) ∧ (G.Adj o.val a ↔ H.Adj z.val b) := by
    have ha := (tip_iff L a).mp (p.tip_left ⟨_,t⟩)
    have hb := (tip_iff M b).mp (p.flip.tip_left ⟨_,t⟩)
    exact ⟨iff_of_false (fun eq => ha (eq ▸ o.property)) (fun eq => hb (eq ▸ z.property)),
      p.centers L M he t r⟩
  rcases h with ⟨o,z,r,rfl,rfl⟩ | h <;> rcases k with ⟨u,v,s,rfl,rfl⟩ | k
  · exact ⟨Subtype.ext_iff.symm.trans ((he.pair r s).trans Subtype.ext_iff),
      iff_of_false (owners_nonadjacent L o.property u.property)
        (owners_nonadjacent M z.property v.property)⟩
  · exact mixed r k
  · obtain ⟨eq,adj⟩ := mixed s h
    exact ⟨eq_comm.trans (eq.trans eq_comm),(G.adj_comm ..).trans (adj.trans (H.adj_comm ..))⟩
  · exact p.pairs h k

/-- A graph move needs just one owner move. The matched partner can
be retained for later turns without spending a second ordinal step. -/
theorem request (p : Tips R) (L : Laws G) (M : Laws H) (sG : Sound G P) (tH : T3 H Q)
    (x : V) : ∃ a : Center G, ∀ {S : Center G → Center H → Prop}, R ≤ S →
      Compatible P Q S → (∃ b, S a b) → ∃ q : Tips S, p.combined ≤ q.combined ∧
        ∃ y, q.combined x y := by
  have owner : ∃ a : Center G, a.val = x ∨ ∃ y, Tri G a.val x y := by
    by_cases hx : Owner G x
    · exact ⟨⟨x,hx⟩,Or.inl rfl⟩
    obtain ⟨o,y,ho,t⟩ := (tip_iff L x).mpr hx
    exact ⟨⟨o,ho⟩,Or.inr ⟨y,t⟩⟩
  obtain ⟨a,ha⟩ := owner
  refine ⟨a,?_⟩
  rintro S le he ⟨b,ab⟩
  have mono (q : Tips S) (larger : p.rel ≤ q.rel) : p.combined ≤ q.combined := by
    rintro u v (⟨i,j,r,rfl,rfl⟩ | t)
    · exact Or.inl ⟨i,j,le _ _ r,rfl,rfl⟩
    · exact Or.inr (larger _ _ t)
  rcases ha with rfl | ⟨y,t⟩
  · exact ⟨p.grow le,mono _ le_rfl,_,Or.inl ⟨a,b,ab,rfl,rfl⟩⟩
  obtain ⟨q,⟨z,hz⟩,sub⟩ := (p.grow le).add L M sG tH he ab t
  exact ⟨q,mono _ sub,z,Or.inr hz⟩

end Tips

end TriangleGraph.CutLift

end VCSimpler.FO
