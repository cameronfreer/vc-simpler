module

public import VCSimpler.FO.AuxiliaryOrderIso
public import VCSimpler.FO.AuxiliaryChildren
public import VCSimpler.FO.AuxiliaryOnePoint

/-! # Extending finite matches of near nodes

The unmarked request below asks for just one new node. A prescribed
similarity above every threshold to an old near node then puts the new
one in every projection. When opening a new level, one auxiliary node
at that level suffices.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {M N : Type} [lang.Structure M] [lang.Structure N]

/-- The parent condition is vacuous on the first level. -/
def ParentAt (i : ℕ) (x p : M) : Prop := ∀ j, i = j+1 → Parent j x p

/-- The three similarity inequalities on a triangle. -/
def SimilarityTriple (a b c : M) : Prop :=
  ¬ (Below a b ∧ Below a c) ∧ ¬ (Below b a ∧ Below b c) ∧ ¬ (Below c a ∧ Below c b)

/-- The fragment of unmarked S5 needed here. Only nonempty finite lists
and similarities strictly above every named threshold are requested.
The parent bound applies only when the parents are distinct. -/
def HighNodeSupply (o : OrderLaws N) : Prop :=
  ∀ (i : ℕ) (p : N), (∀ j, i = j+1 → Node j p) →
  ∀ (ι : Type) [Finite ι] [Nonempty ι] (v : ι → N) (d : ι → OrderPoint N),
    (∀ a, Node i (v a)) → Function.Injective v →
    (∀ a k, Below (o.value k) (d a).val) →
    (∀ a j, i = j+1 → ∀ q t, Parent j (v a) q → Similarity j p q t →
      ¬ Below t (d a).val) →
    (∀ a b t, Similarity i (v a) (v b) t → SimilarityTriple (d a).val (d b).val t) →
      ∃ w, Node i w ∧ ParentAt i w p ∧ ∀ a, Similarity i w (v a) (d a).val

/-- A map on a parent-closed set of near nodes over the prescribed order map. -/
structure NearMatch (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (S : Set M) (f : M → N) : Prop where
  typed : ∀ x ∈ S, ∃ i, Near i x
  near : ∀ {x i}, x ∈ S → Node i x → Near i (f x)
  closed : ∀ {x j p}, x ∈ S → Parent j x p → p ∈ S
  parent : ∀ {x j p}, x ∈ S → Parent j x p → Parent j (f x) (f p)
  sim : ∀ {x y i}, x ∈ S → y ∈ S → ∀ d : OrderPoint M, Similarity i x y d.val →
    Similarity i (f x) (f y) (e.toEquiv d).val

namespace NearMatch

variable {A : Laws M} {B : Laws N} {e : ThresholdIso A.order B.order}
  {S : Set M} {f : M → N} {i j : ℕ} {x y p : M}

private theorem level (o : OrderLaws M) (a : Node i x) (b : Node j x) : i = j := by
  by_contra ne
  exact o.disjoint (.nodes i) (.nodes j) (by simpa using ne) x a b

private theorem similarity (A : Laws M) (a : Node i x) (b : Node i y) (ne : x ≠ y) :
    ∃ d : OrderPoint M, Similarity i x y d.val := by
  obtain ⟨d, s⟩ := (A.nodes.similarity _ _ _ a b ne).exists
  exact ⟨⟨d, (A.nodes.similarity_typed _ _ _ _ s).2.2.2⟩, s⟩

theorem injOn (m : NearMatch A B e S f) : Set.InjOn f S := by
  intro x hx y hy eq
  obtain ⟨i, a⟩ := m.typed x hx
  obtain ⟨j, b⟩ := m.typed y hy
  obtain rfl := level B.order (m.near hx a.node).node (eq.symm ▸ (m.near hy b.node).node)
  by_contra ne
  obtain ⟨d, s⟩ := similarity A a.node b.node ne
  exact (B.nodes.similarity_typed _ _ _ _ (m.sim hx hy d s)).2.2.1 eq

theorem ancestor (m : NearMatch A B e S f) (hy : y ∈ S) (a : Ancestor i x j y) :
    x ∈ S ∧ Ancestor i (f x) j (f y) := by
  induction a with
  | refl n => exact ⟨hy, .refl (m.near hy n).node⟩
  | step _ h ih =>
    obtain ⟨hx, b⟩ := ih (m.closed hy h)
    exact ⟨hx, b.step (m.parent hy h)⟩

private theorem pull (m : NearMatch A B e S f) (hx : x ∈ S) (hy : y ∈ S)
    (a : Node i x) (b : Node i y) {t : N} (s : Similarity i (f x) (f y) t) :
    ∃ d : OrderPoint M, Similarity i x y d.val ∧ (e.toEquiv d).val = t := by
  obtain ⟨u, v, ne, _⟩ := B.nodes.similarity_typed _ _ _ _ s
  obtain ⟨d, sd⟩ := similarity A a b (fun eq => ne (congrArg f eq))
  exact ⟨d, sd, (B.nodes.similarity _ _ _ u v ne).unique (m.sim hx hy d sd) s⟩

private theorem high (B : Laws N) {c w t : N} (a : Near i c) (s : Similarity i w c t)
    (h : ∀ k, Below (B.order.value k) t) : Near i w :=
  (a.ball_iff B.order B.nodes B.marks B.childSupply w).mpr
    ⟨(B.nodes.similarity_typed _ _ _ _ s).1, .inr ⟨t, B.nodes.symm _ _ _ _ s, h⟩⟩

/-- When a level is first visited, take a near representative there.
If its parent differs from the prescribed parent, their similarity is
an upper bound and is itself a legal similarity for the two children. -/
theorem openLevel (B : Laws N) (supply : HighNodeSupply B.order)
    (has : NearLevel N i) (p : N) (hp : ∀ j, i = j+1 → Near j p) :
    ∃ w, Near i w ∧ ParentAt i w p := by
  obtain ⟨z, hz⟩ := has
  cases i with
  | zero => exact ⟨z, hz, fun j h => by omega⟩
  | succ j =>
    obtain ⟨q, hq⟩ := (B.nodes.parent j z hz.node).exists
    have a := hp j rfl
    have b := hz.parent B.nodes B.marks hq
    by_cases eq : p = q
    · subst q
      exact ⟨z, hz, by rintro k h; cases h; exact hq⟩
    obtain ⟨d, sd⟩ := similarity B a.node b.node eq
    have above := a.similarity_upper b B.order B.nodes B.marks sd
    obtain ⟨w, _, par, sim⟩ := supply (j+1) p (fun k h => (hp k h).node) Unit
      (fun _ => z) (fun _ => d) (fun _ => hz.node) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => above) (by
        intro _ k h r t pr st
        cases h
        obtain rfl := (B.nodes.parent j z hz.node).unique hq pr
        obtain rfl := (B.nodes.similarity j _ _ a.node b.node eq).unique st sd
        exact B.order.irrefl _) (by
        intro _ _ _ s
        exact ((B.nodes.similarity_typed _ _ _ _ s).2.2.1 rfl).elim)
    exact ⟨w, high B hz (sim ()) above, par⟩

private theorem candidate (m : NearMatch A B e S f) (supply : HighNodeSupply B.order)
    (fin : S.Finite) (has : NearLevel N i) (nx : Near i x) (fresh : x ∉ S)
    (px : ParentAt i x p) (ready : ∀ j q, Parent j x q → q ∈ S) :
    ∃ w, Near i w ∧ ParentAt i w (f p) ∧ ∀ y ∈ S, ∀ d : OrderPoint M,
      Similarity i x y d.val → Similarity i w (f y) (e.toEquiv d).val := by
  have hp (j) (h : i = j+1) : Near j (f p) :=
    m.near (ready j p (px j h)) (A.nodes.parent_typed _ _ _ (px j h)).2
  let I := {y : M // y ∈ S ∧ Node i y}
  have : Finite I := (fin.subset (show {y | y ∈ S ∧ Node i y} ⊆ S from
    fun _ h => h.1)).to_subtype
  by_cases occ : Nonempty I
  · have ny (a : I) : Near i a.val := by
      obtain ⟨k, b⟩ := m.typed a.val a.property.1
      exact level A.order b.node a.property.2 ▸ b
    choose d hd using (fun a : I => similarity A nx.node a.property.2
      (fun eq => fresh (eq.symm ▸ a.property.1)))
    have above (a : I) (k : ℕ) : Below (B.order.value k) (e.toEquiv (d a)).val := by
      have t := (e.below_iff (A.order.point k) (d a)).mpr
        (nx.similarity_upper (ny a) A.order A.nodes A.marks (hd a) k)
      rw [e.map_point] at t
      exact t
    obtain ⟨w, _, pw, sw⟩ := supply i (f p) (fun j h => (hp j h).node) I
      (fun a => f a.val) (fun a => e.toEquiv (d a))
      (fun a => (m.near a.property.1 a.property.2).node)
      (fun a b eq => Subtype.ext (m.injOn a.property.1 b.property.1 eq)) above (by
        intro a j ij q t pq st
        subst i
        obtain ⟨r, pr⟩ := (A.nodes.parent j _ a.property.2).exists
        obtain rfl := (B.nodes.parent j _ (m.near a.property.1 a.property.2).node).unique
          pq (m.parent a.property.1 pr)
        have par := px j rfl
        obtain ⟨u, su, rfl⟩ := m.pull (ready _ _ par) (m.closed a.property.1 pr)
          (A.nodes.parent_typed _ _ _ par).2 (A.nodes.parent_typed _ _ _ pr).2 st
        exact fun lt => A.nodes.monotone _ _ _ _ _ _ _ par pr (hd a) su
          ((e.below_iff u (d a)).mp lt)) (by
        intro a b t st
        obtain ⟨u, su, rfl⟩ := m.pull a.property.1 b.property.1 a.property.2 b.property.2 st
        simp only [SimilarityTriple, e.below_iff]
        exact ⟨A.nodes.ultrametric _ _ _ _ _ _ _ (hd b) (A.nodes.symm _ _ _ _ su) (hd a),
          A.nodes.ultrametric _ _ _ _ _ _ _ (hd a) su (hd b),
          A.nodes.ultrametric _ _ _ _ _ _ _ (A.nodes.symm _ _ _ _ (hd a)) (hd b) su⟩)
    obtain ⟨a⟩ := occ
    refine ⟨w, high B (m.near a.property.1 a.property.2) (sw a) (above a), pw, ?_⟩
    intro y hy t st
    obtain ⟨u, v, ne, _⟩ := A.nodes.similarity_typed _ _ _ _ st
    let b : I := ⟨y, hy, v⟩
    have eq : t = d b := Subtype.ext ((A.nodes.similarity i _ _ u v ne).unique st (hd b))
    rw [eq]
    exact sw b
  · obtain ⟨w, hw, pw⟩ := openLevel B supply has (f p) hp
    refine ⟨w, hw, pw, ?_⟩
    intro y hy t st
    exact (occ ⟨⟨y, hy, (A.nodes.similarity_typed _ _ _ _ st).2.1⟩⟩).elim

/-- Add one node once its parents have been matched. Only the target
needs to realize high requests. The source supplies all inequalities. -/
theorem extend (m : NearMatch A B e S f) (supply : HighNodeSupply B.order)
    (fin : S.Finite) (has : NearLevel N i) (nx : Near i x)
    (ready : ∀ j q, Parent j x q → q ∈ S) :
    ∃ g, NearMatch A B e (insert x S) g ∧ Set.EqOn g f S := by
  classical
  by_cases fresh : x ∈ S
  · rw [Set.insert_eq_of_mem fresh]
    exact ⟨f, m, Set.eqOn_refl _ _⟩
  have ex : ∃ p, ParentAt i x p := by
    cases i with
    | zero => exact ⟨x, fun j h => by omega⟩
    | succ j =>
      obtain ⟨p, hp⟩ := (A.nodes.parent j x nx.node).exists
      exact ⟨p, by rintro k h; cases h; exact hp⟩
  obtain ⟨p, px⟩ := ex
  obtain ⟨w, nw, pw, sw⟩ := m.candidate supply fin has nx fresh px ready
  let g := Function.update f x w
  have old : Set.EqOn g f S := fun _ h => Function.update_of_ne (by rintro rfl; contradiction) _ _
  have new : g x = w := Function.update_self _ _ _
  have mixed {a j} (ha : a ∈ S) (d : OrderPoint M) (s : Similarity j x a d.val) :
      Similarity j (g x) (g a) (e.toEquiv d).val := by
    obtain rfl := level A.order nx.node (A.nodes.similarity_typed _ _ _ _ s).1
    rw [new, old ha]
    exact sw a ha d s
  refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_⟩, old⟩
  · rintro a (rfl | ha)
    · exact ⟨i, nx⟩
    · exact m.typed a ha
  · rintro a j (rfl | ha) na
    · rw [new, ← level A.order nx.node na]
      exact nw
    · rw [old ha]
      exact m.near ha na
  · rintro a j q (rfl | ha) pa
    · exact .inr (ready _ _ pa)
    · exact .inr (m.closed ha pa)
  · rintro a j q (rfl | ha) pa
    · have na := (A.nodes.parent_typed _ _ _ pa).1
      have ij := level A.order nx.node na
      rw [new, old (ready _ _ pa), (A.nodes.parent j _ na).unique pa (px j ij)]
      exact pw j ij
    · rw [old ha, old (m.closed ha pa)]
      exact m.parent ha pa
  · rintro a b j (rfl | ha) (rfl | hb) d s
    · exact ((A.nodes.similarity_typed _ _ _ _ s).2.2.1 rfl).elim
    · exact mixed hb d s
    · exact B.nodes.symm _ _ _ _ (mixed ha d (A.nodes.symm _ _ _ _ s))
    · rw [old ha, old hb]
      exact m.sim ha hb d s

variable {T : Set M}

/-- A new node may also require adding its missing ancestors. The finite
closed ambient set T bounds all of the intermediate domains. -/
theorem extendAncestors (supply : HighNodeSupply B.order)
    (levels : ∀ i, NearLevel M i → NearLevel N i) (fin : T.Finite)
    (closed : ∀ {a j q}, a ∈ T → Parent j a q → q ∈ T)
    (m : NearMatch A B e S f) (sub : S ⊆ T) (hx : x ∈ T) (nx : Near i x) :
    ∃ U g, NearMatch A B e U g ∧ S ⊆ U ∧ U ⊆ T ∧ x ∈ U ∧ Set.EqOn g f S := by
  induction i generalizing x with
  | zero =>
    have ready (j q) (p : Parent j x q) : q ∈ S := by
      have h := level A.order nx.node (A.nodes.parent_typed _ _ _ p).1
      omega
    obtain ⟨g, mg, old⟩ := m.extend supply (fin.subset sub) (levels _ ⟨x, nx⟩) nx ready
    exact ⟨_, g, mg, Set.subset_insert _ _, Set.insert_subset hx sub, .inl rfl, old⟩
  | succ i ih =>
    obtain ⟨p, px⟩ := (A.nodes.parent i x nx.node).exists
    obtain ⟨U, g, mg, su, ut, pu, old⟩ := ih (closed hx px) (nx.parent A.nodes A.marks px)
    have ready (j q) (h : Parent j x q) : q ∈ U := by
      have ij := level A.order nx.node (A.nodes.parent_typed _ _ _ h).1
      cases ij
      exact (A.nodes.parent i x nx.node).unique px h ▸ pu
    obtain ⟨k, mk, keep⟩ := mg.extend supply (fin.subset ut) (levels _ ⟨x, nx⟩) nx ready
    exact ⟨_, k, mk, su.trans (Set.subset_insert _ _), Set.insert_subset hx ut, .inl rfl,
      fun _ h => (keep (su h)).trans (old h)⟩

/-- Any prescribed finite ancestor-closed enlargement can be matched over
the same order isomorphism, without changing an earlier match. -/
theorem extendFinite (m : NearMatch A B e S f) (supply : HighNodeSupply B.order)
    (levels : ∀ i, NearLevel M i → NearLevel N i) (fin : T.Finite)
    (typed : ∀ a ∈ T, ∃ j, Near j a)
    (closed : ∀ {a j q}, a ∈ T → Parent j a q → q ∈ T) (sub : S ⊆ T) :
    ∃ g, NearMatch A B e T g ∧ Set.EqOn g f S := by
  have cover (D : Set M) (fd : D.Finite) (dt : D ⊆ T) :
      ∃ U g, NearMatch A B e U g ∧ S ⊆ U ∧ U ⊆ T ∧ D ⊆ U ∧ Set.EqOn g f S := by
    induction D, fd using Set.Finite.induction_on with
    | empty => exact ⟨S, f, m, Set.Subset.rfl, sub, Set.empty_subset _, Set.eqOn_refl _ _⟩
    | @insert a D _ _ ih =>
      obtain ⟨ha, hd⟩ := Set.insert_subset_iff.mp dt
      obtain ⟨U, g, mg, su, ut, du, old⟩ := ih hd
      obtain ⟨j, na⟩ := typed a ha
      obtain ⟨W, k, mk, uw, wt, aw, keep⟩ :=
        mg.extendAncestors supply levels fin closed ut ha na
      exact ⟨W, k, mk, su.trans uw, wt, Set.insert_subset aw (du.trans uw),
        fun _ h => (keep (su h)).trans (old h)⟩
  obtain ⟨U, g, mg, _, ut, tu, old⟩ := cover T fin Set.Subset.rfl
  exact ⟨g, (Set.Subset.antisymm ut tu) ▸ mg, old⟩

/-- Start with the empty match. In the bounded case the only remaining
supply assumption concerns single unmarked nodes at upper-bound values. -/
theorem exists_match (e : ThresholdIso A.order B.order) (supply : HighNodeSupply B.order)
    (levels : ∀ i, NearLevel M i → NearLevel N i) (fin : T.Finite)
    (typed : ∀ a ∈ T, ∃ j, Near j a)
    (closed : ∀ {a j q}, a ∈ T → Parent j a q → q ∈ T) :
    ∃ g, NearMatch A B e T g := by
  have empty : NearMatch A B e ∅ (fun _ => B.order.value 0) := by
    constructor <;> intros <;> contradiction
  obtain ⟨g, mg, _⟩ := empty.extendFinite supply levels fin typed closed (Set.empty_subset _)
  exact ⟨g, mg⟩

/-- The matching reflects parents, levels and similarities. Its inverse
on the image can therefore be used for a move on the other side. -/
theorem inverse (m : NearMatch A B e S f) :
    ∃ g, NearMatch B A e.symm (f '' S) g ∧ Set.LeftInvOn g f S := by
  let : Nonempty M := ⟨A.order.value 0⟩
  let g := Function.invFunOn f S
  have left : Set.LeftInvOn g f S := m.injOn.leftInvOn_invFunOn
  have src {x j} (hx : x ∈ S) (n : Node j (f x)) : Near j x := by
    obtain ⟨i, a⟩ := m.typed x hx
    exact level B.order (m.near hx a.node).node n ▸ a
  have par {x j q} (hx : x ∈ S) (p : Parent j (f x) q) :
      ∃ r ∈ S, Parent j x r ∧ f r = q := by
    have n := (B.nodes.parent_typed _ _ _ p).1
    obtain ⟨r, pr⟩ := (A.nodes.parent j x (src hx n).node).exists
    exact ⟨r, m.closed hx pr, pr, (B.nodes.parent j _ n).unique (m.parent hx pr) p⟩
  refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_⟩, left⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, a⟩ := m.typed x hx
    exact ⟨i, m.near hx a.node⟩
  · rintro _ j ⟨x, hx, rfl⟩ n
    rw [left hx]
    exact src hx n
  · rintro _ j q ⟨x, hx, rfl⟩ p
    obtain ⟨r, hr, _, eq⟩ := par hx p
    exact ⟨r, hr, eq⟩
  · rintro _ j q ⟨x, hx, rfl⟩ p
    obtain ⟨r, hr, pr, rfl⟩ := par hx p
    rw [left hx, left hr]
    exact pr
  · rintro _ _ i ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ d s
    obtain ⟨u, v, _⟩ := B.nodes.similarity_typed _ _ _ _ s
    obtain ⟨t, st, eq⟩ := m.pull hx hy (src hx u).node (src hy v).node s
    have et : e.symm.toEquiv d = t := e.toEquiv.symm_apply_eq.mpr (Subtype.ext eq.symm)
    rw [left hx, left hy, et]
    exact st

/-- Extend in the reverse direction and return to the original orientation. -/
theorem back (m : NearMatch A B e S f) (supply : HighNodeSupply A.order)
    (levels : ∀ i, NearLevel N i → NearLevel M i) {U : Set N} (fin : U.Finite)
    (typed : ∀ a ∈ U, ∃ j, Near j a)
    (closed : ∀ {a j q}, a ∈ U → Parent j a q → q ∈ U) (sub : f '' S ⊆ U) :
    ∃ T g, T.Finite ∧ NearMatch A B e T g ∧ S ⊆ T ∧ Set.EqOn g f S ∧ g '' T = U := by
  obtain ⟨r, mr, left⟩ := m.inverse
  obtain ⟨k, mk, old⟩ := mr.extendFinite supply levels fin typed closed sub
  obtain ⟨g, mg, inv⟩ := mk.inverse
  have kept {x} (hx : x ∈ S) : k (f x) = x :=
    (old (Set.mem_image_of_mem f hx)).trans (left hx)
  refine ⟨k '' U, g, fin.image k, mg, ?_, ?_, ?_⟩
  · exact fun x hx => ⟨f x, sub (Set.mem_image_of_mem f hx), kept hx⟩
  · intro x hx
    exact (congrArg g (kept hx)).symm.trans (inv (sub (Set.mem_image_of_mem f hx)))
  · exact inv.image_image

end NearMatch

/-- A threshold isomorphism prescribes all order positions for S5. -/
theorem ThresholdIso.orderMatchThrough {o : OrderLaws M} {p : OrderLaws N}
    (e : ThresholdIso o p) (h : ℕ) :
    OrderMatchThrough h (fun x => (e.toEquiv x).val) :=
  ⟨fun _ _ eq => e.toEquiv.injective (Subtype.ext eq), fun x => (e.toEquiv x).property,
    e.below_iff, fun k _ => e.threshold_iff k⟩

/-- An actual S5 move on closed diagrams. When the level is already
represented, the ordered similarity to that representative forces the
new image to be near. This also preserves every other near node in Q
and leaves the image closed for a move in the reverse direction. -/
theorem OnePoint.extend_near {h i : ℕ} {P Q : Set M} {z : M}
    (step : OnePoint h P Q z) (A : Laws M) (B : Laws N)
    (e : ThresholdIso A.order B.order) (fin : Q.Finite) (hi : i < h)
    (nz : Near i z) (a : P) (na : Near i a.val) {f : P → N}
    (m : (Restriction.diagram h (Subtype.val : P → M)).Matches f)
    (agree : ∀ b : P, ∀ hb : InOrder b.val, f b = (e.toEquiv ⟨b.val, hb⟩).val)
    (oldNear : ∀ b : P, ∀ j, Near j b.val → Near j (f b)) :
    ∃ g : Q → N, (Restriction.diagram h (Subtype.val : Q → M)).Matches g ∧
      (∀ b : P, g ⟨b.val, step.sub b.property⟩ = f b) ∧
      (∀ b : Q, ∀ hb : InOrder b.val, g b = (e.toEquiv ⟨b.val, hb⟩).val) ∧
      ClosedThrough h (Set.range g) ∧ ∀ b : Q, ∀ j, Near j b.val → Near j (g b) := by
  obtain ⟨g, mg, old, orders, closed⟩ := step.extend_in_models A B
    (Nat.zero_lt_of_lt hi) fin m (e.orderMatchThrough h) agree
  refine ⟨g, mg, old, orders, closed, ?_⟩
  let x : Q := ⟨z, step.mem⟩
  let y : Q := ⟨a.val, step.sub a.property⟩
  have ne : z ≠ a.val := fun eq => step.fresh (eq.symm ▸ a.property)
  obtain ⟨d, sd⟩ := NearMatch.similarity A nz.node na.node ne
  let t : Q := ⟨d.val, step.closed.similarity i hi z step.mem a.val y.property d.val sd⟩
  have sim : Similarity i (g x) (g y) (g t) := by
    have hs := (Restriction.similarity_iff h (Subtype.val : Q → M) i x y t).mpr ⟨hi, sd⟩
    rw [Restriction.eq_diagram rfl mg] at hs
    exact ((Restriction.similarity_iff h g i x y t).mp hs).2
  have ny : Near i (g y) := by
    change Near i (g ⟨a.val, step.sub a.property⟩)
    rw [old a]
    exact oldNear a i na
  have new : Near i (g x) := by
    apply NearMatch.high B ny sim
    intro k
    rw [orders t d.property]
    have lt := (e.below_iff (A.order.point k) d).mpr
      (nz.similarity_upper na A.order A.nodes A.marks sd k)
    rw [e.map_point] at lt
    exact lt
  intro b j nb
  rcases step.cover b.val b.property with mem | ord | eq
  · let c : P := ⟨b.val, mem⟩
    have hb : g b = f c := old c
    rw [hb]
    exact oldNear c j nb
  · exact (A.order.disjoint .order (.nodes j) (by simp) _ ord nb.node).elim
  · have bx : b = x := Subtype.ext eq
    subst b
    have ij := NearMatch.level A.order (x := z) nz.node nb.node
    exact ij ▸ new

end VCSimpler.FO.Auxiliary
