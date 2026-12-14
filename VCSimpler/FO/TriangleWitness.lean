module

public import VCSimpler.FO.TriangleModel

/-! # Witnesses for allowed tests

Insert the triangles one at a time, keeping the two lists of tips independent.
When a new test uses an old triangle, its center identifies the position, even
if the test lists the two tips in the opposite order. Rigidity then identifies
the whole test with the one being built. -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open TrianglePattern

variable {V : Type} {G : SimpleGraph V} {P : Tests V} {k m : ℕ}
  {c a b : Fin k → V} {S : Set (Fin k)}

private theorem single_comm (i j : Fin k) : Single i j ↔ Single j i :=
  ⟨adj_symm, adj_symm⟩

private theorem single_ne (hk : 6 ≤ k) {i j : Fin k} (h : Single i j) : i ≠ j := by
  rintro rfl
  unfold Single Adj Along Pendant at h
  omega

/-- The count of cross edges is independent of the order of either pair of tips. -/
private theorem transfer_single {p q : Prop} {A B C D : Set V} {x y u v : V}
    (src : Links p A B x y) (dst : Links q C D u v)
    (left : (A = C ∧ B = D) ∨ (A = D ∧ B = C))
    (right : (x = u ∧ y = v) ∨ (x = v ∧ y = u)) (hp : p) : q := by
  by_contra hq
  rw [Links, ite_eq_left hp] at src
  rw [Links, ite_eq_right hq] at dst
  rcases left with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases right with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- The two sides of the partition are independent, and distinct positions
have exactly the links specified by the test. -/
private def Pair (G : SimpleGraph V) (i j : Fin k) (x y u v : V) : Prop :=
  ¬ G.Adj x u ∧ ¬ G.Adj y v ∧
    (i ≠ j → Links (Single i j) {z | G.Adj x z} {z | G.Adj y z} u v)

private structure Diagram (G : SimpleGraph V) (c a b : Fin k → V) (S : Set (Fin k)) : Prop where
  tri : ∀ i ∈ S, Tri G (c i) (a i) (b i)
  pair : ∀ i ∈ S, ∀ j ∈ S, Pair G i j (a i) (b i) (a j) (b j)

/-- One old tip determines its center and its partner. -/
private theorem Diagram.read (H : Diagram G c a b S)
    (L : Laws G) (own : ∀ i, Owner G (c i)) {o x y : V}
    (hx : x ∈ a '' S ∪ b '' S) (ho : Owner G o) (t : Tri G o x y) :
    ∃ j ∈ S, o = c j ∧ ((x = a j ∧ y = b j) ∨ (x = b j ∧ y = a j)) := by
  rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have old := H.tri j hj
    have e := owner_unique L (own j) ho old.1 t.1
    subst o
    exact ⟨j, hj, rfl, .inl ⟨rfl, (fibre_matching L (own j) old.1).unique t.2 old.2⟩⟩
  · have old := (H.tri j hj).flip
    have e := owner_unique L (own j) ho old.1 t.1
    subst o
    exact ⟨j, hj, rfl, .inr ⟨rfl, (fibre_matching L (own j) old.1).unique t.2 old.2⟩⟩

/-- Any test completed by the proposed triangle must read the entire target
tuple, in order. Only preservation of single pairs is needed for rigidity. -/
private theorem Diagram.allowed (H : Diagram G c a b S) (L : Laws G)
    (hk : 6 ≤ k) (own : ∀ j, Owner G (c j)) (ok : P k c)
    {n : Fin k} {A B : Set V} (new : ∀ j ∈ S, Links (Single n j) A B (a j) (b j))
    (hm : 6 ≤ m) {i : Fin m} {d : Fin m → V}
    (test : NewTest G (a '' S ∪ b '' S) A B (c n) i d) : P m d := by
  obtain ⟨inj, di, x, y, atNew, old⟩ := test
  have locate (j : Fin m) : ∃ t : Fin k, d j = c t ∧ (j = i → t = n) ∧
      (j ≠ i → t ∈ S ∧ ((x j = a t ∧ y j = b t) ∨ (x j = b t ∧ y j = a t))) := by
    by_cases e : j = i
    · subst j
      exact ⟨n, di, fun _ => rfl, fun h => (h rfl).elim⟩
    obtain ⟨hx, _, ho, tr, _⟩ := atNew j e
    obtain ⟨t, ht, eq, tips⟩ := H.read L own hx ho tr
    exact ⟨t, eq, fun h => (e h).elim, fun _ => ⟨ht, tips⟩⟩
  choose f centers atI elsewhere using locate
  have fi : f i = n := atI i rfl
  have finj : Function.Injective f := by
    intro j l e
    apply inj
    rw [centers, centers, e]
  have fromNew (j : Fin m) (hj : j ≠ i) (h : Single i j) : Single (f i) (f j) := by
    rw [fi]
    obtain ⟨mem, tips⟩ := elsewhere j hj
    exact transfer_single (atNew j hj).2.2.2.2 (new _ mem) (.inl ⟨rfl, rfl⟩) tips h
  have pres : Preserves f := by
    refine ⟨finj, ?_⟩
    intro j l h
    have ne := single_ne hm h
    by_cases ej : j = i
    · subst j
      exact fromNew l ne.symm h
    by_cases el : l = i
    · subst l
      exact adj_symm (fromNew j ne (adj_symm h))
    obtain ⟨mj, tj⟩ := elsewhere j ej
    obtain ⟨ml, tl⟩ := elsewhere l el
    apply transfer_single (old j l ej el ne) ((H.pair _ mj _ ml).2.2 (finj.ne ne)) _ tl h
    rcases tj with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  obtain ⟨rfl, fixed⟩ := TrianglePattern.rigid hm hk pres
  have eq : d = c := funext fun j => (centers j).trans (congrArg c (Fin.ext (fixed j)))
  exact eq.symm ▸ ok

private theorem Pair.swap {i j : Fin k} {x y u v : V} (h : Pair G i j x y u v) :
    Pair G j i u v x y := by
  refine ⟨fun e => h.1 e.symm, fun e => h.2.1 e.symm, fun ne => ?_⟩
  have links := h.2.2 ne.symm
  rw [single_comm j i]
  simp only [Links, Set.mem_ofPred_eq] at links ⊢
  rw [G.adj_comm u x, G.adj_comm u y, G.adj_comm v x, G.adj_comm v y]
  by_cases s : Single i j <;> simp only [s, ↓reduceIte] at links ⊢ <;> tauto

private theorem Diagram.add (H : Diagram G c a b S) {n : Fin k} (hn : n ∉ S)
    {x y : V} (t : Tri G (c n) x y)
    (pairs : ∀ j ∈ S, Pair G n j x y (a j) (b j)) :
    Diagram G c (Function.update a n x) (Function.update b n y) (insert n S) := by
  have ne {i : Fin k} (hi : i ∈ S) : i ≠ n := fun e => hn (e ▸ hi)
  constructor
  · rintro i (rfl | hi)
    · simpa only [Function.update_self] using t
    · simpa only [Function.update_of_ne (ne hi)] using H.tri i hi
  · rintro i (rfl | hi) j (rfl | hj)
    · exact ⟨G.irrefl, G.irrefl, fun e => (e rfl).elim⟩
    · simpa only [Function.update_self, Function.update_of_ne (ne hj)] using pairs j hj
    · simpa only [Function.update_self, Function.update_of_ne (ne hi)] using (pairs i hi).swap
    · simpa only [Function.update_of_ne (ne hi), Function.update_of_ne (ne hj)] using
        H.pair i hi j hj

/-- The new second tip sees every old first tip. The new first tip sees just
the old second tips at double pairs. -/
private theorem Diagram.extend (H : Diagram G c a b S) (E : T3 G P) (L : Laws G)
    (hk : 6 ≤ k) (inj : Function.Injective c) (own : ∀ j, Owner G (c j)) (ok : P k c)
    (fin : S.Finite) {n : Fin k} (hn : n ∉ S) :
    ∃ a' b', Diagram G c a' b' (insert n S) := by
  let D := a '' S ∪ b '' S
  let A := b '' {j | j ∈ S ∧ ¬ Single n j}
  let B := a '' S
  have sub : A ⊆ b '' S := by
    rintro _ ⟨j, ⟨hj, _⟩, rfl⟩
    exact ⟨j, hj, rfl⟩
  have ma (j) (hj : j ∈ S) : a j ∈ B := ⟨j, hj, rfl⟩
  have mb (j) (hj : j ∈ S) : b j ∈ b '' S := ⟨j, hj, rfl⟩
  have closed : ClosedTips G D := by
    rintro _ (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨c j, b j, own j, H.tri j hj, .inr (mb j hj)⟩
    · exact ⟨c j, a j, own j, (H.tri j hj).flip, .inl (ma j hj)⟩
  have indA : Independent G A := by
    rintro _ ⟨i, ⟨hi, _⟩, rfl⟩ _ ⟨j, ⟨hj, _⟩, rfl⟩
    exact (H.pair i hi j hj).2.1
  have indB : Independent G B := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact (H.pair i hi j hj).1
  have outside (j) (hj : j ∈ S) : b j ∉ B :=
    fun h => indB (ma j hj) h (H.tri j hj).2.2
  have dis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨j, ⟨hj, _⟩, rfl⟩
    exact outside j hj
  have foreign : ∀ z ∈ A ∪ B, ¬ G.Adj (c n) z := by
    rintro _ (⟨j, ⟨hj, _⟩, rfl⟩ | ⟨j, hj, rfl⟩) e
    · exact hn (inj (owner_unique L (own n) (own j) e (H.tri j hj).2.1) ▸ hj)
    · exact hn (inj (owner_unique L (own n) (own j) e (H.tri j hj).1) ▸ hj)
  have new (j) (hj : j ∈ S) : Links (Single n j) A B (a j) (b j) := by
    have no : a j ∉ A := fun h => Set.disjoint_left.mp dis h (ma j hj)
    have iff : b j ∈ A ↔ ¬ Single n j := by
      refine ⟨?_, fun h => ⟨j, ⟨hj, h⟩, rfl⟩⟩
      rintro ⟨i, ⟨hi, h⟩, e⟩
      have edge : G.Adj (c i) (b j) := e ▸ (H.tri i hi).2.1
      have eq := inj (owner_unique L (own j) (own i) (H.tri j hj).2.1 edge)
      exact eq ▸ h
    by_cases s : Single n j <;> simp [Links, no, iff, ma j hj, outside j hj, s]
  obtain ⟨x, y, t, _, _, edges⟩ :=
    E (c n) (own n) D A B ((fin.image a).union (fin.image b)) closed
      (sub.trans Set.subset_union_right) Set.subset_union_left indA indB dis foreign
      (fun _ hm _ _ => H.allowed L hk own ok new hm)
  refine ⟨_, _, H.add hn t ?_⟩
  intro j hj
  obtain ⟨xa, ya⟩ := edges (a j) (.inl (ma j hj))
  obtain ⟨xb, yb⟩ := edges (b j) (.inr (mb j hj))
  refine ⟨fun h => Set.disjoint_left.mp dis (xa.mp h) (ma j hj),
    fun h => outside j hj (yb.mp h), fun _ => ?_⟩
  simpa only [Links, Set.mem_ofPred_eq, xa, ya, xb, yb] using new j hj

/-- Under the triangle laws, extension by one triangle realizes every allowed
test on an injective tuple of centers. -/
theorem T3.complete (E : T3 G P) (L : Laws G) : Complete G P := by
  intro k hk c inj own ok
  have build (S : Set (Fin k)) (fin : S.Finite) : ∃ a b, Diagram G c a b S := by
    induction S, fin using Set.Finite.induction_on with
    | empty =>
      exact ⟨c, c, fun _ h => False.elim h, fun _ h => False.elim h⟩
    | @insert n S hn fin ih =>
      obtain ⟨a, b, H⟩ := ih
      exact H.extend E L hk inj own ok fin hn
  obtain ⟨a, b, H⟩ := build Set.univ Set.finite_univ
  exact ⟨a, b, inj, fun i => ⟨own i, H.tri i (Set.mem_univ i)⟩,
    fun i j => (H.pair i (Set.mem_univ i) j (Set.mem_univ j)).2.2⟩

end VCSimpler.FO.TriangleGraph
