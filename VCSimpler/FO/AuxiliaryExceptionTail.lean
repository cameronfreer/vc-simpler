module

public import VCSimpler.FO.AuxiliarySystem
public import VCSimpler.FO.AuxiliaryExceptional

/-! # Closing a finite diagram to the full finite surviving block

Fix a finite list of runs meeting every eventual equality class.
On a stable tail each edge comes from a run through the first stable
level. After finitely many identifications the support is therefore
contained in the union of the chosen runs.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {A : Laws M} {p : ℕ → M} {F : Finset (Run p)}

/-- One or more representatives of each actual survivor. -/
def Exhausts (A : Laws M) (F : Finset (Run p)) : Prop :=
  ∀ r : Run p, ∃ s ∈ F, point A r = point A s

theorem exists_exhausting (A : Laws M) (p : ℕ → M) [Finite (Point A p)] :
    ∃ F : Finset (Run p), Exhausts A F := by
  classical
  let _ := Fintype.ofFinite (Point A p)
  let r : Point A p → Run p := Quotient.out
  exact ⟨univ.image r,fun x => ⟨r (point A x),mem_image_of_mem r (mem_univ _),
    (Quotient.out_eq (point A x)).symm⟩⟩

def supportAt (F : Finset (Run p)) (i : ℕ) : Finset M :=
  F.biUnion fun r => r.edge i

theorem supportAt_vertex (A : Laws M) (i : ℕ) (x : M) (hx : x ∈ supportAt F i) :
    Vertex i x := by
  obtain ⟨r,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨a,ha,eq⟩ := (r.follows.tail (Nat.zero_le i)).listed A
  rw [← eq] at h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact ha.2.1 j

theorem supportAt_step {i : ℕ} {U V : Finset M}
    (step : Step (i+1) (p (i+1)) U V) (sub : supportAt F i ⊆ U) :
    supportAt F (i+1) ⊆ V := by
  intro x hx
  obtain ⟨r,hr,h⟩ := mem_biUnion.mp hx
  exact step.output ((subset_biUnion_of_mem (fun r : Run p => r.edge i) hr).trans sub)
    (r.follows i (Nat.zero_le i)) h

/-- From a common level onwards every edge in this stable tail is a
chosen representative at its current level. -/
theorem Tail.exhausted (t : Tail A p) (path : MarkedPath p) (full : Exhausts A F) :
    ∃ k ≥ t.k, ∀ i ≥ k, ∀ a : t.E i, ∃ s ∈ F, a.val = s.edge i := by
  classical
  choose r hr using fun a : t.E t.k => t.exists_run (Preimages.onto A) path le_rfl a
  have origin (i : ℕ) (hi : t.k ≤ i) (a : t.E i) :
      ∃ b : t.E t.k, a.val = (r b).edge i := by
    induction i,hi using Nat.le_induction with
    | base => exact ⟨a,(hr a).symm⟩
    | succ j hj ih =>
      obtain ⟨b,eq⟩ := (t.stable j hj).e.surjective a
      obtain ⟨c,hc⟩ := ih b
      have m := (t.stable j hj).entry b
      rw [eq,hc] at m
      exact ⟨c,Moves.unique A m ((r c).follows j (Nat.zero_le _))⟩
  choose s hs eq using fun a => full (r a)
  choose k hk using fun a => (point_eq_iff A _ _).mp (eq a)
  refine ⟨max t.k (univ.sup k),le_max_left _ _,?_⟩
  intro i hi a
  obtain ⟨b,hb⟩ := origin i ((le_max_left _ _).trans hi) a
  exact ⟨s b,hs b,hb.trans (hk b i ((le_sup (f := k) (mem_univ b)).trans
    ((le_max_right _ _).trans hi)))⟩

/-- Starting with any finite set of vertices containing the chosen
representatives, iterating the actual path maps eventually gives
exactly those representatives, with stable maps at every later step. -/
theorem Exhausts.propagate (full : Exhausts A F) (co : A.order.Cofinal)
    (path : MarkedPath p) (n : ℕ) (U : Finset M) (vert : ∀ x ∈ U, Vertex n x)
    (sub : supportAt F n ⊆ U) :
    ∃ W : ℕ → Finset M, W n = U ∧
      (∀ i ≥ n, Step (i+1) (p (i+1)) (W i) (W (i+1))) ∧
      ∃ k > n, ∀ i ≥ k, W i = supportAt F i ∧
        Nonempty (Stable A (i+1) (p (i+1)) (W i) (W (i+1))) := by
  obtain ⟨V,hV,step,b,stable⟩ := stable_tail A co n (fun j => p (n+j+1)) vert
  let W (i : ℕ) := V (i-n)
  have start : W n = U := by simpa [W] using hV
  have advance (i) (hi : n ≤ i) : Step (i+1) (p (i+1)) (W i) (W (i+1)) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    simpa [W, Nat.add_assoc] using step j
  have st (i) (hi : n+b ≤ i) :
      Nonempty (Stable A (i+1) (p (i+1)) (W i) (W (i+1))) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
    simpa [W,Nat.add_assoc] using stable j (by omega)
  let t : Tail A p := ⟨W,n+b,fun i hi => (st i hi).some⟩
  obtain ⟨k,lo,cover⟩ := t.exhausted path full
  change n+b ≤ k at lo
  have inc (i) (hi : n ≤ i) : supportAt F i ⊆ W i := by
    induction i,hi using Nat.le_induction with
    | base => rwa [start]
    | succ i hi ih => exact supportAt_step (advance i hi) ih
  refine ⟨W,start,advance,k+1,by omega,?_⟩
  rintro (_|i) hi
  · omega
  refine ⟨Finset.Subset.antisymm ?_ (inc _ (by omega)),st _ (by omega)⟩
  intro x hx
  obtain ⟨a,y,d,ha,hx⟩ := (advance i (by omega) x).mp hx
  have mem : univ.image y ∈ edgesOn A.toLocalLaws (i+2) (W (i+1)) :=
    (mem_edgesOn _).mpr ⟨(sub_image _).mpr (fun z hz =>
      (advance i (by omega) z).mpr ⟨a,y,d,ha,hz⟩),y,(target A d).1,rfl⟩
  obtain ⟨s,hs,eq⟩ := cover (i+1) (by omega) ⟨_,mem⟩
  change univ.image y = s.edge (i+1) at eq
  exact mem_biUnion.mpr ⟨s,hs,by rw [← eq]; exact hx.elim fun j hj => mem_image.mpr ⟨j,mem_univ _,hj⟩⟩


/-- A cut with a specified end block. There is no other node at
the last level and all the preceding path nodes are retained. -/
structure FullCut (p : ℕ → M) (F : Finset (Run p)) (i : ℕ) (D : Set M) : Prop where
  fin : D.Finite
  closed : ClosedThrough (i+1) D
  keep : ∀ x ∈ D, Retained (i+1) x
  path : ∀ j ≤ i, p j ∈ D
  node : ∀ x ∈ D, Node i x → x = p i
  vertices : ∀ x, Vertex i x → (x ∈ D ↔ x ∈ supportAt F i)

namespace FullCut

variable {n i : ℕ} {D : Set M} {W : ℕ → Finset M}

omit [DecidableEq M] in
private theorem idx (A : Laws M) {x : M} {s t : SortTag} (u : InSort s x) (v : InSort t x) :
    s = t := by
  by_contra ne
  exact A.order.disjoint s t ne _ u v

omit [DecidableEq M] in
private theorem low (A : Laws M) {j : ℕ} {x : M} (k : Retained (n+1) x) :
    Node j x ∨ Vertex j x → j ≤ n := by
  intro v
  rcases k with o | ⟨i,hi,b⟩ | ⟨i,hi,b⟩ <;> rcases v with t | t
  all_goals
    first
    | have eq := idx A t o; simp at eq
    | have eq := idx A t b; simp at eq
  all_goals omega

/-- An upper bound on the closure with the path continued above n.
All additional vertices come from iterating the actual path maps. -/
private def bound (D : Set M) (p : ℕ → M) (W : ℕ → Finset M) (n : ℕ) : Set M :=
  {x | x ∈ D ∨ InOrder x ∨ (∃ j > n, x = p j) ∨ ∃ j > n, x ∈ W j}

private theorem bounds (A : Laws M) (path : MarkedPath p)
    (cl : ClosedThrough (n+1) D) (keep : ∀ x ∈ D, Retained (n+1) x)
    (pn : p n ∈ D) (base : ∀ x, x ∈ W n ↔ x ∈ D ∧ Vertex n x)
    (step : ∀ i ≥ n, Step (i+1) (p (i+1)) (W i) (W (i+1))) :
    (∀ h, ClosedThrough h (bound D p W n)) ∧
    (∀ j > n, ∀ x ∈ bound D p W n, Node j x → x = p j) ∧
    (∀ j > n, ∀ x ∈ bound D p W n, Vertex j x → x ∈ W j) := by
  let E := bound D p W n
  have nd (i) := A.marks.typed i _ (path.marked i)
  have vt (i) (hi : n < i) (x) (hx : x ∈ W i) : Vertex i x := by
    cases i with
    | zero => omega
    | succ i => exact (step i (by omega)).vertices A x hx
  have nodes (j) (x) (hx : x ∈ E) (nx : Node j x) :
      (j ≤ n ∧ x ∈ D) ∨ (n < j ∧ x = p j) := by
    rcases hx with m | o | ⟨i,hi,rfl⟩ | ⟨i,hi,u⟩
    · exact .inl ⟨low A (keep _ m) (.inl nx),m⟩
    · exact (A.order.disjoint (.nodes j) .order (by simp) x nx o).elim
    · have eq := SortTag.nodes.inj (idx A nx (nd i))
      exact eq.symm ▸ Or.inr ⟨hi,rfl⟩
    · exact (A.order.disjoint (.nodes j) (.vertices i) (by simp) _ nx (vt _ hi _ u)).elim
  have verts (j) (x) (hx : x ∈ E) (vx : Vertex j x) :
      (j ≤ n ∧ x ∈ D) ∨ (n < j ∧ x ∈ W j) := by
    rcases hx with m | o | ⟨i,hi,rfl⟩ | ⟨i,hi,u⟩
    · exact .inl ⟨low A (keep _ m) (.inr vx),m⟩
    · exact (A.order.disjoint (.vertices j) .order (by simp) x vx o).elim
    · exact (A.order.disjoint (.vertices j) (.nodes i) (by simp) _ vx (nd i)).elim
    · have eq := SortTag.vertices.inj (idx A vx (vt _ hi _ u))
      exact .inr ⟨by omega,eq.symm ▸ u⟩
  refine ⟨?_,fun j hj x hx nx =>
    ((nodes j x hx nx).resolve_left (fun a => hj.not_ge a.1)).2,
    fun j hj x hx vx => ((verts j x hx vx).resolve_left (fun a => hj.not_ge a.1)).2⟩
  intro h
  constructor
  · intro i hi x hx y par
    rcases nodes _ _ hx (A.nodes.parent_typed _ _ _ par).1 with ⟨le,m⟩ | ⟨lt,rfl⟩
    · exact .inl (cl.parent i (by omega) _ m y par)
    have eq := (A.nodes.parent i _ (nd (i+1))).unique par (path.parent i)
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | gt
    · exact .inl (eq.symm ▸ pn)
    · exact .inr (.inr (.inl ⟨i,gt,eq⟩))
  · intro i nz hi z hz a ha y tr
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne i)
    obtain ⟨_,ndz,_,input,_⟩ := (A.maps (i+1)).typed _ _ _ tr
    have av (j) := verts i (a j) (ha (Set.mem_range_self j)) (input.2.1 j)
    rcases nodes _ _ hz ndz with ⟨le,m⟩ | ⟨lt,rfl⟩
    · have sub : Set.range a ⊆ D := Set.range_subset_iff.mpr fun j =>
        ((av j).resolve_right (fun b => by omega)).2
      exact fun _ hx => .inl (cl.transfer (i+1) (by omega) _ m a sub y tr hx)
    by_cases eq : y = fun _ => p (i+1)
    · subst y
      exact Set.range_subset_iff.mpr fun _ => hz
    have sub : Set.range a ⊆ (W i : Set M) := by
      apply Set.range_subset_iff.mpr
      intro j
      rcases av j with ⟨le,m⟩ | ⟨_,u⟩
      · obtain rfl : n = i := by omega
        exact (base _).mpr ⟨m,input.2.1 j⟩
      · exact u
    exact fun x hx => .inr (.inr (.inr ⟨_,lt,(step i (by omega) x).mpr
      ⟨a,y,⟨tr,eq⟩,sub,hx⟩⟩))
  · exact fun i _ x t => .inr (.inl (A.order.threshold_mem _ _ t))
  · exact fun _ _ _ _ _ _ _ s => .inr (.inl (A.nodes.similarity_typed _ _ _ _ s).2.2.2)
  · exact fun _ _ _ _ _ _ _ w => .inr (.inl (A.weights.typed _ _ _ _ w).2.2.2)

end FullCut


open FiniteClosure

/-- Any finite request can be closed to the full surviving block at
every sufficiently late level. Thus the height of the cut can be
chosen simultaneously in two models. -/
theorem Exhausts.cuts (full : Exhausts A F) (co : A.order.Cofinal)
    (path : MarkedPath p) {S : Set M} (fin : S.Finite) {n : ℕ}
    (keep : ∀ x ∈ S, Retained (n+1) x) :
    ∃ k > n, ∀ i ≥ k,
      Nonempty (Stable A (i+1) (p (i+1)) (supportAt F i) (supportAt F (i+1))) ∧
      ∃ D : Set M, S ⊆ D ∧ FullCut p F i D := by
  classical
  let T := insert (p n) (S ∪ (supportAt F n : Set M))
  let D := carrier (n+1) T
  have sub : T ⊆ D := subset_carrier _ _
  have fd : D.Finite := carrier_finite A.toLocalLaws _
    ((fin.union (supportAt F n).finite_toSet).insert _)
  have cd : ClosedThrough (n+1) D := carrier_closed A.toLocalLaws _ _
  have kd : ∀ x ∈ D, Retained (n+1) x := by
    apply carrier_retained A.toLocalLaws
    rintro x (rfl|hx|hx)
    · exact .inr (.inl ⟨n,Nat.lt_succ_self _,A.marks.typed _ _ (path.marked n)⟩)
    · exact keep _ hx
    · exact .inr (.inr ⟨n,Nat.lt_succ_self _,supportAt_vertex A _ _ hx⟩)
  have fu : {x ∈ D | Vertex n x}.Finite := fd.subset fun _ h => h.1
  let U := fu.toFinset
  have base (x) : x ∈ U ↔ x ∈ D ∧ Vertex n x := fu.mem_toFinset
  have inc : supportAt F n ⊆ U := fun x hx =>
    (base x).mpr ⟨sub (.inr (.inr hx)),supportAt_vertex A _ _ hx⟩
  obtain ⟨W,eq,step,k,hk,st⟩ := full.propagate co path n U
    (fun x hx => ((base x).mp hx).2) inc
  have start (x) : x ∈ W n ↔ x ∈ D ∧ Vertex n x := eq.symm ▸ base x
  obtain ⟨upper,nodes,verts⟩ := FullCut.bounds A path cd kd (sub (.inl rfl)) start step
  refine ⟨k,hk,fun i hi => ⟨?_,?_⟩⟩
  · rw [← (st i hi).1,← (st (i+1) (by omega)).1]
    exact (st i hi).2
  have ni := hk.trans_le hi
  let L := insert (p i) (D ∪ (supportAt F i : Set M))
  let Q := carrier (i+1) L
  have low : L ⊆ Q := subset_carrier _ _
  have up : Q ⊆ FullCut.bound D p W n := by
    apply carrier_least (upper (i+1))
    rintro x (rfl|hx|hx)
    · exact .inr (.inr (.inl ⟨i,ni,rfl⟩))
    · exact .inl hx
    · exact .inr (.inr (.inr ⟨i,ni,by rw [(st i hi).1]; exact hx⟩))
  have cq : ClosedThrough (i+1) Q := carrier_closed A.toLocalLaws _ _
  refine ⟨Q,fun x hx => low (.inr (.inl (sub (.inr (.inl hx))))),
    carrier_finite A.toLocalLaws _ ((fd.union (supportAt F i).finite_toSet).insert _),
    cq,?_,fun j hj => cq.ancestor (path.ancestor A.marks hj) (Nat.lt_succ_self _) (low (.inl rfl)),
    fun x hx => nodes i ni x (up hx),?_⟩
  · apply carrier_retained A.toLocalLaws
    rintro x (rfl|hx|hx)
    · exact .inr (.inl ⟨i,Nat.lt_succ_self _,A.marks.typed _ _ (path.marked i)⟩)
    · rcases kd x hx with o | ⟨j,hj,v⟩ | ⟨j,hj,v⟩
      · exact .inl o
      · exact .inr (.inl ⟨j,by omega,v⟩)
      · exact .inr (.inr ⟨j,by omega,v⟩)
    · exact .inr (.inr ⟨i,Nat.lt_succ_self _,supportAt_vertex A _ _ hx⟩)
  · intro x vx
    exact ⟨fun hx => (st i hi).1 ▸ verts i ni x (up hx) vx,fun hx => low (.inr (.inr hx))⟩


open Restriction

/-- Once the continued path and end block have been matched, S5 fills
in the rest of the finite diagram. Its image is a cut on the other
side, with the prescribed end block and no extra top-level points. -/
theorem FullCut.fill {N : Type} [lang.Structure N] [DecidableEq N]
    {q : ℕ → N} {G : Finset (Run q)} {i : ℕ} {D P : Set M} {f : P → N}
    (cut : FullCut p F i D) (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (path : MarkedPath p) (other : MarkedPath q)
    (sub : P ⊆ D) (cl : ClosedThrough (i+1) P)
    (m : (diagram (i+1) (Subtype.val : P → M)).Matches f)
    (ord : ∀ a : P, ∀ ha : InOrder a.val, f a = (e.toEquiv ⟨a.val,ha⟩).val)
    (top : p i ∈ P) (matchTop : f ⟨p i,top⟩ = q i)
    (last : ∀ x ∈ supportAt F i, x ∈ P)
    (ends : ∀ x : P, x.val ∈ supportAt F i → f x ∈ supportAt G i)
    (covers : ∀ y ∈ supportAt G i, y ∈ Set.range f) :
    ∃ g : D → N, Exceptional.Match A B e i D g ∧
      (∀ x : P, g ⟨x.val,sub x.property⟩ = f x) ∧ FullCut q G i (Set.range g) := by
  have hp : Near i (f ⟨p i,top⟩) := matchTop.symm ▸ other.near B.marks i
  obtain ⟨g,mg,old,og,cg,ag⟩ := B.extend_below_near A e (Nat.succ_pos i) cut.fin
    sub cl cut.closed cut.keep m ord ⟨p i,top⟩ (path.near A.marks i) hp
  have eq := eq_diagram rfl mg
  have mem : q i ∈ Set.range g :=
    ⟨_,(old ⟨p i,top⟩).trans matchTop⟩
  let _ : Finite D := cut.fin.to_subtype
  refine ⟨g,⟨cut.closed,mg,og,fun a j hj => ag a j (Nat.lt_succ_of_le hj)⟩,old,
    Set.finite_range _,cg,?_,fun j hj =>
      cg.ancestor (other.ancestor B.marks hj) (Nat.lt_succ_self _) mem,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [← retained_iff _ g x,← eq]
    exact (retained_iff _ _ _).mpr (cut.keep _ x.property)
  · rintro _ ⟨x,rfl⟩ ny
    have t := (Restriction.node_iff _ g i x).mpr ⟨Nat.lt_succ_self _,ny⟩
    rw [← eq] at t
    have ex : x.val = p i := cut.node _ x.property ((Restriction.node_iff _ _ _ _).mp t).2
    exact (congrArg g (show x = ⟨p i,sub top⟩ from Subtype.ext ex)).trans
      ((old ⟨p i,top⟩).trans matchTop)
  · intro y vy
    constructor
    · rintro ⟨x,rfl⟩
      have t := (Restriction.vertex_iff _ g i x).mpr ⟨Nat.lt_succ_self _,vy⟩
      rw [← eq] at t
      have hx := (cut.vertices x.val ((Restriction.vertex_iff _ _ _ _).mp t).2).mp x.property
      have ext : g x = f ⟨x.val,last _ hx⟩ := old ⟨_,last _ hx⟩
      rw [ext]
      exact ends _ hx
    · intro hy
      obtain ⟨x,hx⟩ := covers y hy
      exact ⟨_,(old x).trans hx⟩


/-- The small continuation whose diagram must be matched before S5.
It does not depend on the new finite request. -/
def continuation (P : Set M) (p : ℕ → M) (F : Finset (Run p)) (i : ℕ) :=
  carrier (i+1) (insert (p i) (P ∪ (supportAt F i : Set M)))

/-- To make an arbitrary finite move in a finite-system model, it
suffices to match the bare continuations at arbitrarily late levels.
The entire correspondence on the continuation is retained. -/
theorem Exhausts.move {N : Type} [lang.Structure N] [DecidableEq N]
    {q : ℕ → N} {G : Finset (Run q)} (full : Exhausts A F) (B : Laws N)
    (e : ThresholdIso A.order B.order) (co : A.order.Cofinal)
    (path : MarkedPath p) (other : MarkedPath q)
    {P S : Set M} {n : ℕ} (fin : (P ∪ S).Finite)
    (keep : ∀ x ∈ P ∪ S, Retained (n+1) x) (R : M → N → Prop)
    (advance : ∀ k, ∃ i ≥ k,
      ∃ f : continuation P p F i → N,
        (diagram (i+1) (Subtype.val : continuation P p F i → M)).Matches f ∧
        (∀ a, ∀ ha : InOrder a.val, f a = (e.toEquiv ⟨a.val,ha⟩).val) ∧
        (∀ a, a.val = p i → f a = q i) ∧
        (∀ a, a.val ∈ supportAt F i → f a ∈ supportAt G i) ∧
        (∀ y ∈ supportAt G i, y ∈ Set.range f) ∧
        ∀ a, R a.val (f a)) :
    ∃ i > n, ∃ (D : Set M) (g : D → N), P ∪ S ⊆ D ∧
      FullCut p F i D ∧ FullCut q G i (Set.range g) ∧ Exceptional.Match A B e i D g ∧
      ∀ a : D, a.val ∈ continuation P p F i → R a.val (g a) := by
  obtain ⟨k,hk,late⟩ := full.cuts co path fin keep
  obtain ⟨i,hi,f,m,ord,top,ends,cover,rel⟩ := advance k
  obtain ⟨_,D,sub,cut⟩ := late i hi
  let C := continuation P p F i
  have low : insert (p i) (P ∪ (supportAt F i : Set M)) ⊆ C := subset_carrier _ _
  have inc : C ⊆ D := by
    apply carrier_least cut.closed
    rintro x (rfl|hx|hx)
    · exact cut.path _ le_rfl
    · exact sub (.inl hx)
    · exact (cut.vertices _ (supportAt_vertex A _ _ hx)).mpr hx
  obtain ⟨g,mg,old,cg⟩ := cut.fill A B e path other inc (carrier_closed A.toLocalLaws _ _)
    m ord (low (.inl rfl)) (top _ rfl) (fun _ hx => low (.inr (.inr hx))) ends cover
  refine ⟨i,hk.trans_le hi,D,g,sub,cut,cg,mg,?_⟩
  intro a ha
  have eq : g a = f ⟨a.val,ha⟩ := old ⟨_,ha⟩
  rw [eq]
  exact rel ⟨a.val,ha⟩

end VCSimpler.FO.Auxiliary.Survival
