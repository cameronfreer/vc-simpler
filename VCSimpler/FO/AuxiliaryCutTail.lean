module

public import VCSimpler.FO.AuxiliaryExceptionTail
public import VCSimpler.FO.AuxiliaryExceptionLimit

/-! # Stable end blocks for finite requests on a marked path

Only the edges forced by the finite request have to be followed. Their
eventual block is finite even when the system of survivors is infinite.
A larger prescribed block may use different representatives of the
same points. After the identifications have occurred one may insert all
its vertices at the last level, since closure requires no preimages.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset FiniteClosure

variable {M : Type} [lang.Structure M] [DecidableEq M] {A : Laws M} {p : ℕ → M}
  {F G : Finset (Run p)} {S D : Set M} {i n : ℕ}

section Blocks

variable [DecidableEq (Point A p)] (co : A.order.Cofinal) (path : MarkedPath p)

/-- Inclusion of finite sets of points gives inclusion of their edge
supports at every sufficiently late level, for any representatives. -/
theorem supportAt_eventually_subset
    (sub : F.image (point A) ⊆ G.image (point A)) :
    ∃ k, ∀ i ≥ k, supportAt F i ⊆ supportAt G i := by
  classical
  have ex (r : ↥F) : ∃ k, ∀ i ≥ k, r.val.edge i ⊆ supportAt G i := by
    obtain ⟨s,hs,eq⟩ := mem_image.mp (sub (mem_image_of_mem (point A) r.property))
    obtain ⟨k,hk⟩ := (point_eq_iff A _ _).mp eq
    exact ⟨k,fun i hi => by
      rw [← hk i hi]
      exact subset_biUnion_of_mem (fun r : Run p => r.edge i) hs⟩
  choose k hk using ex
  refine ⟨univ.sup k,fun i hi x hx => ?_⟩
  obtain ⟨r,hr,hx⟩ := mem_biUnion.mp hx
  exact hk ⟨r,hr⟩ i ((le_sup (f := k) (mem_univ _)).trans hi) hx

include co path

/-- Read a stable tail at any of its levels. All the actual edges of the
decoding are represented, and their system table is the decoded one. -/
private theorem Tail.coordinates (t : Tail A p) (hi : t.k ≤ i)
    (d : DecodedBlock A.toLocalLaws (i+1) (t.W i)) :
    ∃ (r : Fin d.k → Run p) (e : Fin d.k ↪ Point A p),
      (∀ j, (r j).edge i = (d.edge j).val) ∧
      (∀ j, point A (r j) = e j) ∧ Unsigned.enumerate (system co path).data e = d.p := by
  choose r hr using fun j => t.exists_run (Preimages.onto A) path hi (d.edge j)
  have mem (j) : t.Has i ((r j).edge i) := hr j ▸ (d.edge j).property
  have inj : Function.Injective (fun j => point A (r j)) := by
    intro a b eq
    have h := (t.equal_at hi (mem a) (mem b)).mp eq
    rw [hr,hr] at h
    exact d.edge.injective (Subtype.ext h)
  let u : Tail A p := ⟨t.W,i,fun j hj => t.stable j (hi.trans hj)⟩
  refine ⟨r,⟨_,inj⟩,hr,fun _ => rfl,system_reads co path ?_⟩
  exact ⟨d.admissible,r,fun _ => rfl,i,u.reads (d := d) r hr⟩

/-- A stable tail has a finite block of representatives. These runs
enumerate all its edges throughout the tail. -/
theorem Tail.finite_block (t : Tail A p) :
    ∃ F : Finset (Run p), (system co path).data.part (F.image (point A)) ∧
      ∀ i ≥ t.k, ∀ a, t.Has i a ↔ ∃ r ∈ F, r.edge i = a := by
  classical
  let d := t.decode t.k le_rfl
  obtain ⟨r,e,hr,he,read⟩ := t.coordinates co path le_rfl d
  refine ⟨univ.image r,?_,?_⟩
  · have eq : (univ.image r).image (point A) = univ.map e := by
      rw [image_image, map_eq_image]
      exact congrArg (fun f => univ.image f) (funext he)
    rw [eq]
    change (Unsigned.enumerate (system co path).data e).part univ
    rw [read]
    exact d.admissible.laws.whole
  intro i hi a
  constructor
  · intro ha
    induction i,hi using Nat.le_induction generalizing a with
    | base =>
      obtain ⟨j,hj⟩ := d.edge.surjective ⟨_,ha⟩
      exact ⟨_,mem_image_of_mem r (mem_univ j),(hr j).trans (congrArg Subtype.val hj)⟩
    | succ i hi ih =>
      obtain ⟨b,hb⟩ := (t.stable i hi).e.surjective ⟨_,ha⟩
      obtain ⟨s,hs,eq⟩ := ih b.val b.property
      have m := (t.stable i hi).entry b
      rw [hb,← eq] at m
      exact ⟨s,hs,Moves.unique A (s.follows i (Nat.zero_le _)) m⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    exact t.carries le_rfl (hr j ▸ (d.edge j).property) hi

/-- Inside a stable cover, a system subblock has no further edges
on the union of its vertices. -/
private theorem Tail.subblock (t : Tail A p) (hi : t.k ≤ i)
    (part : (system co path).data.part (F.image (point A)))
    (inside : ∀ r ∈ F, t.Has i (r.edge i)) {a : Finset M}
    (ha : a ∈ edgesOn A.toLocalLaws (i+1) (supportAt F i)) :
    ∃ r ∈ F, r.edge i = a := by
  classical
  let d := t.decode i hi
  obtain ⟨r,e,hr,he,read⟩ := t.coordinates co path hi d
  have atIndex (s) (hs : s ∈ F) : ∃ j, (d.edge j).val = s.edge i ∧ e j = point A s := by
    obtain ⟨j,hj⟩ := d.edge.surjective ⟨_,inside s hs⟩
    have eq : (d.edge j).val = s.edge i := congrArg Subtype.val hj
    exact ⟨j,eq,(he j).symm.trans ((t.equal_at hi (hr j ▸ (d.edge j).property)
      (inside s hs)).mpr ((hr j).trans eq))⟩
  have sub : F.image (point A) ⊆ univ.map e := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := atIndex s hs
    exact mem_map.mpr ⟨j,mem_univ _,hj⟩
  obtain ⟨B,_,eq⟩ := subset_map_iff.mp sub
  have closed : d.p.part B := by
    rw [← read]
    change (system co path).data.part (B.map e)
    rwa [← eq]
  have sup : supportAt F i ⊆ B.biUnion (fun j => (d.edge j).val) := by
    intro x hx
    obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,jx,hj⟩ := atIndex s hs
    have mem : e j ∈ B.map e := by rw [← eq,hj]; exact mem_image_of_mem _ hs
    exact mem_biUnion.mpr ⟨j,(mem_map' e).mp mem,by rwa [jx]⟩
  obtain ⟨suba,edge⟩ := (mem_edgesOn _).mp ha
  have whole : t.Has i a := by
    refine (mem_edgesOn _).mpr ⟨suba.trans (sup.trans ?_),edge⟩
    intro x hx
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hx
    exact ((mem_edgesOn _).mp (d.edge j).property).1 h
  obtain ⟨j,hj⟩ := d.edge.surjective ⟨_,whole⟩
  have ja : (d.edge j).val = a := congrArg Subtype.val hj
  have jb := (d.part B).mp closed j (by rw [ja]; exact suba.trans sup)
  have mem : e j ∈ F.image (point A) := by rw [eq]; exact mem_map_of_mem e jb
  obtain ⟨s,hs,hsj⟩ := mem_image.mp mem
  exact ⟨s,hs,((t.equal_at hi (inside s hs) (hr j ▸ (d.edge j).property)).mp
    (hsj.trans (he j).symm)).trans ((hr j).trans ja)⟩

/-- For any representatives of a system block, eventually all edges on
their support occur in the given family, and the next support consists
exactly of the defined outputs. -/
theorem block_steps (part : (system co path).data.part (F.image (point A))) :
    ∃ k, ∀ i ≥ k,
      (∀ a ∈ edgesOn A.toLocalLaws (i+1) (supportAt F i), ∃ r ∈ F, r.edge i = a) ∧
      Step (i+1) (p (i+1)) (supportAt F i) (supportAt F (i+1)) := by
  obtain ⟨W,_,mem,k,st⟩ := cover_runs A co F
  let t : Tail A p := ⟨W,k,fun i hi => (st i hi).some⟩
  refine ⟨k,fun i hi => ?_⟩
  have all := fun a => t.subblock co path hi part (fun r hr => mem r hr i) (a := a)
  refine ⟨all,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨r,hr,hx⟩ := mem_biUnion.mp hx
    obtain ⟨a,y,d,ha,hy⟩ := r.follows i (Nat.zero_le i)
    rw [← hy,← mem_coe,range_image] at hx
    refine ⟨a,y,d,(sub_image a).mp ?_,hx⟩
    rw [ha]
    exact subset_biUnion_of_mem (fun r : Run p => r.edge i) hr
  · rintro ⟨a,y,d,ha,hx⟩
    obtain ⟨r,hr,eq⟩ := all (univ.image a) ((mem_edgesOn _).mpr
      ⟨(sub_image a).mpr ha,a,(source A d).1,rfl⟩)
    have m := r.follows i (Nat.zero_le i)
    rw [eq] at m
    have out := Moves.unique A m (show Moves _ _ _ (univ.image y) from ⟨a,y,d,rfl,rfl⟩)
    exact mem_biUnion.mpr ⟨r,hr,by rw [out,← mem_coe,range_image]; exact hx⟩

/-- Every system block, including the empty block, is stable on its
own support at all sufficiently late levels. -/
theorem block_stable (part : (system co path).data.part (F.image (point A))) :
    ∃ k, ∀ i ≥ k, Nonempty (Stable A (i+1) (p (i+1))
      (supportAt F i) (supportAt F (i+1))) := by
  obtain ⟨k,hk⟩ := block_steps co path part
  obtain ⟨b,hb⟩ := stabilize A co (start := k) (fun j => p (k+j+1))
    (fun j => supportAt F (k+j)) (supportAt_vertex A k)
    (fun j => (hk (k+j) (by omega)).2)
  refine ⟨k+b,fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  obtain ⟨light,⟨e,he⟩,_⟩ := hb j (by omega)
  exact ⟨⟨e,he,supportAt_vertex A _,light⟩⟩

end Blocks

section Closure

omit [DecidableEq M] in
private theorem raiseKeep {x : M} (le : i ≤ n) (r : Retained i x) : Retained n x := by
  rcases r with o | ⟨j,hj,h⟩ | ⟨j,hj,h⟩
  · exact .inl o
  · exact .inr (.inl ⟨j,hj.trans_le le,h⟩)
  · exact .inr (.inr ⟨j,hj.trans_le le,h⟩)

omit [DecidableEq M] in
private theorem sortEq (A : Laws M) {x : M} {s t : SortTag}
    (hs : InSort s x) (ht : InSort t x) : s = t := by
  by_contra ne
  exact A.order.disjoint _ _ ne _ hs ht

omit [DecidableEq M] in
private theorem lowIndex (A : Laws M) {x : M} (r : Retained (n+1) x)
    (h : Node i x ∨ Vertex i x) : i ≤ n := by
  rcases r with o | ⟨j,hj,v⟩ | ⟨j,hj,v⟩ <;> rcases h with a | a
  all_goals
    first
    | have eq := sortEq A a o; simp at eq
    | have eq := sortEq A a v; simp at eq
  all_goals omega

/-- A starting diagram may contain other nodes at the top. After one
step only the specified path node remains at the new top. -/
private structure Base (p : ℕ → M) (i : ℕ) (D : Set M) (U : Finset M) : Prop where
  fin : D.Finite
  closed : ClosedThrough (i+1) D
  keep : ∀ x ∈ D, Retained (i+1) x
  top : p i ∈ D
  vertices : ∀ x, Vertex i x → (x ∈ D ↔ x ∈ U)

variable {U V T : Finset M} (A) (path : MarkedPath p)

include A path in
private theorem Base.next (b : Base p i D U)
    (step : Step (i+1) (p (i+1)) U V) (sub : V ⊆ T)
    (vert : ∀ x ∈ T, Vertex (i+1) x) :
    ∃ E : Set M, D ⊆ E ∧ Base p (i+1) E T ∧
      ∀ x ∈ E, Node (i+1) x → x = p (i+1) := by
  let R := insert (p (i+1)) (D ∪ (T : Set M))
  let H : Set M := {x | x ∈ R ∨ InOrder x}
  have np := A.marks.typed _ _ (path.marked (i+1))
  have node (j x) (hx : x ∈ H) (v : Node j x) :
      (j ≤ i ∧ x ∈ D) ∨ (j = i+1 ∧ x = p (i+1)) := by
    rcases hx with (rfl|h|h) | h
    · exact .inr ⟨SortTag.nodes.inj (sortEq A v np),rfl⟩
    · exact .inl ⟨lowIndex A (b.keep _ h) (.inl v),h⟩
    · have eq := sortEq A v (vert _ h)
      simp at eq
    · have eq := sortEq A v h
      simp at eq
  have vertex (j x) (hx : x ∈ H) (v : Vertex j x) :
      (j ≤ i ∧ x ∈ D) ∨ (j = i+1 ∧ x ∈ T) := by
    rcases hx with (rfl|h|h) | h
    · have eq := sortEq A v np
      simp at eq
    · exact .inl ⟨lowIndex A (b.keep _ h) (.inr v),h⟩
    · exact .inr ⟨SortTag.vertices.inj (sortEq A v (vert _ h)),h⟩
    · have eq := sortEq A v h
      simp at eq
  have old : D ⊆ H := fun _ hx => .inl (.inr (.inl hx))
  have cl : ClosedThrough (i+2) H := by
    constructor
    · intro j _ x hx y par
      rcases node _ x hx (A.nodes.parent_typed _ _ _ par).1 with ⟨le,m⟩ | ⟨eq,rfl⟩
      · exact old (b.closed.parent j (by omega) x m y par)
      obtain rfl : j = i := by omega
      have ey := (A.nodes.parent _ _ np).unique par (path.parent _)
      exact old (ey.symm ▸ b.top)
    · intro j nz _ z hz a ha y tr
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne j)
      obtain ⟨_,nd,_,input,_⟩ := (A.maps (j+1)).typed _ _ _ tr
      have av (r) := vertex j (a r) (ha (Set.mem_range_self r)) (input.2.1 r)
      rcases node _ _ hz nd with ⟨le,m⟩ | ⟨eq,rfl⟩
      · have h : Set.range a ⊆ D := Set.range_subset_iff.mpr fun r =>
          ((av r).resolve_right (by rintro ⟨e,_⟩; omega)).2
        exact (b.closed.transfer _ (by omega) z m a h y tr).trans old
      obtain rfl : j = i := by omega
      by_cases eqy : y = fun _ => p (j+1)
      · subst y
        exact Set.range_subset_iff.mpr fun _ => hz
      have h : Set.range a ⊆ (U : Set M) := Set.range_subset_iff.mpr fun r =>
        (b.vertices _ (input.2.1 r)).mp ((av r).resolve_right (by rintro ⟨e,_⟩; omega)).2
      exact fun x hx => .inl (.inr (.inr (sub ((step x).mpr ⟨a,y,⟨tr,eqy⟩,h,hx⟩))))
    · exact fun j _ x t => .inr (A.order.threshold_mem j x t)
    · exact fun _ _ _ _ _ _ _ s => .inr (A.nodes.similarity_typed _ _ _ _ s).2.2.2
    · exact fun _ _ _ _ _ _ _ w => .inr (A.weights.typed _ _ _ _ w).2.2.2
  let E := carrier (i+2) R
  have lo : R ⊆ E := subset_carrier _ _
  have up : E ⊆ H := carrier_least cl (fun _ h => .inl h)
  refine ⟨E,fun _ h => lo (.inr (.inl h)),⟨carrier_finite A.toLocalLaws _
    ((b.fin.union T.finite_toSet).insert _),carrier_closed A.toLocalLaws _ _,?_,
    lo (.inl rfl),?_⟩,?_⟩
  · apply carrier_retained A.toLocalLaws
    rintro x (rfl|h|h)
    · exact .inr (.inl ⟨_,Nat.lt_succ_self _,np⟩)
    · exact raiseKeep (Nat.le_succ _) (b.keep x h)
    · exact .inr (.inr ⟨_,Nat.lt_succ_self _,vert x h⟩)
  · intro x v
    exact ⟨fun h => ((vertex _ x (up h) v).resolve_left
      (fun a => (Nat.not_succ_le_self i) a.1)).2,fun h => lo (.inr (.inr h))⟩
  · exact fun x h v => ((node _ x (up h) v).resolve_left
      (fun a => (Nat.not_succ_le_self i) a.1)).2

include A in
private theorem FullCut.contains (cut : FullCut p F i D) (sub : S ⊆ D) :
    Survival.continuation S p F i ⊆ D := by
  apply carrier_least cut.closed
  rintro x (rfl|hx|hx)
  · exact cut.path _ le_rfl
  · exact sub hx
  · exact (cut.vertices x (supportAt_vertex A _ _ hx)).mpr hx

include A path in
/-- A smaller continuation containing the prescribed endpoint is already
a full cut, by minimality of finite closure. -/
theorem FullCut.continuation (cut : FullCut p F i D) (sub : S ⊆ D) :
    FullCut p F i (Survival.continuation S p F i) := by
  have lo : insert (p i) (S ∪ (supportAt F i : Set M)) ⊆ Survival.continuation S p F i :=
    subset_carrier _ _
  have up := cut.contains A sub
  have cl : ClosedThrough (i+1) (Survival.continuation S p F i) :=
    carrier_closed A.toLocalLaws _ _
  refine ⟨cut.fin.subset up,cl,fun x h => cut.keep x (up h),?_,
    fun x h => cut.node x (up h),fun x hx => ⟨fun h => (cut.vertices x hx).mp (up h),
      fun h => lo (.inr (.inr h))⟩⟩
  exact fun j hj => cl.ancestor (path.ancestor A.marks hj) (Nat.lt_succ_self _) (lo (.inl rfl))

include A path in
private theorem Base.advance (b : Base p n D U)
    {W : ℕ → Finset M} (start : W n = U)
    (steps : ∀ i ≥ n, Step (i+1) (p (i+1)) (W i) (W (i+1)))
    (sub : S ⊆ D) (hi : n < i) (endpoints : W i ⊆ supportAt F i) :
    FullCut p F i (continuation S p F i) := by
  have bases (j) (hj : n ≤ j) : ∃ E, D ⊆ E ∧ Base p j E (W j) := by
    induction j,hj using Nat.le_induction with
    | base => exact ⟨D,Set.Subset.rfl,by rwa [start]⟩
    | succ j hj ih =>
      obtain ⟨E,de,base⟩ := ih
      obtain ⟨H,eh,bh,_⟩ := base.next A path (steps j hj) (Finset.Subset.refl _)
        ((steps j hj).vertices A)
      exact ⟨H,de.trans eh,bh⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨E,de,base⟩ := bases j (by omega)
  obtain ⟨H,eh,bh,nd⟩ := base.next A path (steps j (by omega)) endpoints (supportAt_vertex A _)
  have cut : FullCut p F (j+1) H := ⟨bh.fin,bh.closed,bh.keep,
    fun a ha => bh.closed.ancestor (path.ancestor A.marks ha) (Nat.lt_succ_self _) bh.top,
    nd,bh.vertices⟩
  exact cut.continuation A path (sub.trans (de.trans eh))

end Closure

/-- Continue an old cut by just its path and its successive images,
allowing a larger support at the chosen last level. -/
theorem FullCut.advance (cut : FullCut p F n D) (A : Laws M) (path : MarkedPath p)
    (steps : ∀ j ≥ n, Step (j+1) (p (j+1)) (supportAt F j) (supportAt F (j+1)))
    (hi : n < i) (sub : supportAt F i ⊆ supportAt G i) :
    FullCut p G i (Survival.continuation D p G i) := by
  have b : Base p n D (supportAt F n) :=
    ⟨cut.fin,cut.closed,cut.keep,cut.path _ le_rfl,cut.vertices⟩
  exact b.advance A path (W := supportAt F) rfl steps Set.Subset.rfl hi sub

variable [DecidableEq (Point A p)]

/-- A finite request and an end block that suffices at every late level.
The last level may already be enlarged before closing the diagram. -/
structure CutTail (co : A.order.Cofinal) (path : MarkedPath p) (S : Set M)
    (F : Finset (Run p)) : Prop where
  block : (system co path).data.part (F.image (point A))
  late : ∃ k, ∀ i ≥ k,
    Nonempty (Stable A (i+1) (p (i+1)) (supportAt F i) (supportAt F (i+1))) ∧
    ∀ G : Finset (Run p), supportAt F i ⊆ supportAt G i →
      FullCut p G i (continuation S p G i)

variable {co : A.order.Cofinal} {path : MarkedPath p}

/-- Any block enlargement works, even if its representatives and the
original runs agree only after finitely many mergers. -/
theorem CutTail.enlarge (c : CutTail co path S F)
    (sub : F.image (point A) ⊆ G.image (point A))
    (part : (system co path).data.part (G.image (point A))) :
    CutTail co path S G := by
  obtain ⟨a,ha⟩ := c.late
  obtain ⟨b,hb⟩ := supportAt_eventually_subset sub
  obtain ⟨k,hk⟩ := block_stable co path part
  exact ⟨part,max (max a b) k,fun i hi => ⟨hk i (by omega),
    fun R h => (ha i (by omega)).2 R ((hb i (by omega)).trans h)⟩⟩

/-- At every sufficiently late level the continuation is a full cut, and
each later step carries the entire block, without additional edges. -/
theorem CutTail.cuts (c : CutTail co path S F) :
    ∃ k, ∀ i ≥ k, FullCut p F i (continuation S p F i) ∧
      Nonempty (Stable A (i+1) (p (i+1)) (supportAt F i) (supportAt F (i+1))) ∧
      (∀ a ∈ edgesOn A.toLocalLaws (i+1) (supportAt F i), ∃ r ∈ F, r.edge i = a) ∧
      Step (i+1) (p (i+1)) (supportAt F i) (supportAt F (i+1)) := by
  obtain ⟨a,ha⟩ := c.late
  obtain ⟨b,hb⟩ := block_steps co path c.block
  refine ⟨max a b,fun i hi => ?_⟩
  obtain ⟨stable,cut⟩ := ha i (by omega)
  exact ⟨cut F (Finset.Subset.refl _),stable,hb i (by omega)⟩

omit [DecidableEq (Point A p)] in
/-- Once an actual step has been taken, the vertex set consists precisely
of the vertices on its edges. -/
private theorem step_support {U V : Finset M} (step : Step (i+1) (p (i+1)) U V)
    (cover : ∀ a, a ∈ edgesOn A.toLocalLaws (i+2) V ↔ ∃ r ∈ F, r.edge (i+1) = a) :
    V = supportAt F (i+1) := by
  ext x
  constructor
  · intro h
    obtain ⟨a,y,d,ha,hx⟩ := (step x).mp h
    have mem : univ.image y ∈ edgesOn A.toLocalLaws (i+2) V :=
      (mem_edgesOn _).mpr ⟨(sub_image _).mpr (fun z hz =>
        (step z).mpr ⟨a,y,d,ha,hz⟩),y,(target A d).1,rfl⟩
    obtain ⟨r,hr,eq⟩ := (cover _).mp mem
    exact mem_biUnion.mpr ⟨r,hr,by rw [eq,← mem_coe,range_image]; exact hx⟩
  · intro hx
    obtain ⟨r,hr,h⟩ := mem_biUnion.mp hx
    exact ((mem_edgesOn _).mp ((cover _).mpr ⟨r,hr,rfl⟩)).1 h

omit [DecidableEq (Point A p)] [DecidableEq M] in
private theorem closure_path_mono (A : Laws M) (path : MarkedPath p) (le : n ≤ i) :
    carrier (n+1) (insert (p n) S) ⊆ carrier (i+1) (insert (p i) S) := by
  have cl := carrier_closed A.toLocalLaws (i+1) (insert (p i) S)
  have inc := subset_carrier (i+1) (insert (p i) S)
  apply carrier_least (cl.truncate (Nat.succ_le_succ le))
  rintro x (rfl|h)
  · exact cl.ancestor (path.ancestor A.marks le) (Nat.lt_succ_self _) (inc (.inl rfl))
  · exact inc (.inr h)

omit [DecidableEq (Point A p)] [DecidableEq M] in
private theorem forced_step (A : Laws M) (path : MarkedPath p) {U V : Finset M}
    (step : Step (i+1) (p (i+1)) U V)
    (sub : (U : Set M) ⊆ carrier (i+1) (insert (p i) S)) :
    (V : Set M) ⊆ carrier (i+2) (insert (p (i+1)) S) := by
  intro x hx
  obtain ⟨a,y,d,ha,hy⟩ := (step x).mp hx
  exact (carrier_closed A.toLocalLaws _ _).transfer _ (Nat.lt_succ_self _) _
    (subset_carrier (i+2) (insert (p (i+1)) S) (Set.mem_insert _ _)) a
    (ha.trans (sub.trans (closure_path_mono A path (Nat.le_succ _)))) y d.1 hy

/-- Any run whose edge is forced by the request and the path at even
one level must be represented in the chosen end block. -/
theorem CutTail.covers (c : CutTail co path S F) {r : Run p}
    (forced : (r.edge n : Set M) ⊆ carrier (n+1) (insert (p n) S)) :
    point A r ∈ F.image (point A) := by
  have follows (j) (hj : n ≤ j) :
      (r.edge j : Set M) ⊆ carrier (j+1) (insert (p j) S) := by
    induction j,hj using Nat.le_induction with
    | base => exact forced
    | succ j hj ih =>
      obtain ⟨a,y,d,ha,hy⟩ := r.follows j (Nat.zero_le _)
      rw [← hy,range_image]
      rw [← ha,range_image] at ih
      exact (carrier_closed A.toLocalLaws _ _).transfer _ (Nat.lt_succ_self _) _
        (subset_carrier (j+2) (insert (p (j+1)) S) (Set.mem_insert _ _)) a
        (ih.trans (closure_path_mono A path (Nat.le_succ _))) y d.1
  obtain ⟨k,hk⟩ := c.cuts
  let i := max k n
  obtain ⟨cut,_,all,_⟩ := hk i (le_max_left _ _)
  have inc : carrier (i+1) (insert (p i) S) ⊆ continuation S p F i :=
    carrier_mono A.toLocalLaws le_rfl (Set.insert_subset_insert Set.subset_union_left)
  obtain ⟨a,ha,ea⟩ := (r.follows.tail (Nat.zero_le i)).listed A
  have sub : r.edge i ⊆ supportAt F i := by
    intro x hx
    have vx : Vertex i x := by
      rw [← ea] at hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact ha.2.1 j
    exact (cut.vertices x vx).mp (inc (follows i (le_max_right _ _) hx))
  obtain ⟨s,hs,eq⟩ := all _ ((mem_edgesOn _).mpr ⟨sub,a,ha.1,ea⟩)
  exact mem_image.mpr ⟨s,hs,Quotient.sound (show s.meet r from ⟨i,eq⟩)⟩

/-- Propagate the actual top vertices, then enumerate the stable tail.
This uses only the finite diagram, with no bound on the survivor system. -/
private theorem Base.cutTail {U : Finset M} (b : Base p n D U)
    (co : A.order.Cofinal) (path : MarkedPath p) (sub : S ⊆ D)
    (vert : ∀ x ∈ U, Vertex n x) (seed : D ⊆ carrier (n+1) (insert (p n) S)) :
    ∃ F : Finset (Run p), CutTail co path S F ∧
      ∃ k, ∀ i ≥ k, FullCut p F i (carrier (i+1) (insert (p i) S)) := by
  obtain ⟨V,hV,step,m,stable⟩ := stable_tail A co n (fun j => p (n+j+1)) vert
  let W (i : ℕ) := V (i-n)
  have start : W n = U := by simpa [W] using hV
  have steps (i) (hi : n ≤ i) : Step (i+1) (p (i+1)) (W i) (W (i+1)) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    simpa [W, Nat.add_assoc] using step j
  have st (i) (hi : n+m ≤ i) :
      Nonempty (Stable A (i+1) (p (i+1)) (W i) (W (i+1))) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
    simpa [W,Nat.add_assoc] using stable j (by omega)
  let t : Tail A p := ⟨W,n+m,fun j hj => (st j hj).some⟩
  obtain ⟨F,part,all⟩ := t.finite_block co path
  have eq (i) (hi : n+m+1 ≤ i) : W i = supportAt F i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact step_support (A := A) (steps j (by omega))
      (all (j+1) (show n+m ≤ j+1 by omega))
  have forced (i) (hi : n ≤ i) : (W i : Set M) ⊆ carrier (i+1) (insert (p i) S) := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [start]
      exact fun x hx => seed ((b.vertices x (vert x hx)).mpr hx)
    | succ j hj ih => exact forced_step A path (steps j hj) ih
  have tail : CutTail co path S F := by
    refine ⟨part,n+m+1,fun i hi => ⟨?_,fun G hg =>
      b.advance A path start steps sub (by omega) (by rw [eq i hi]; exact hg)⟩⟩
    rw [← eq i hi,← eq (i+1) (by omega)]
    exact st i (by omega)
  refine ⟨F,tail,n+m+1,fun i hi => ?_⟩
  have cut := b.advance A path start steps sub (by omega) (eq i hi).le
  have same : continuation S p F i = carrier (i+1) (insert (p i) S) := by
    apply Set.Subset.antisymm
    · apply carrier_least (carrier_closed A.toLocalLaws _ _)
      have inc := subset_carrier (i+1) (insert (p i) S)
      rintro x (rfl|h|h)
      · exact inc (.inl rfl)
      · exact inc (.inr h)
      · rw [← eq i hi] at h
        exact forced i (by omega) h
    · exact carrier_mono A.toLocalLaws le_rfl (Set.insert_subset_insert Set.subset_union_left)
  rwa [same] at cut

/-- The initial block is forced by the request itself. Closing just the
request and the late path node already gives exactly its support. -/
theorem exists_exact_cut_tail (co : A.order.Cofinal) (path : MarkedPath p)
    (fin : S.Finite) (named : ∀ x ∈ S, x ∉ Exceptional.unused M) :
    ∃ F : Finset (Run p), CutTail co path S F ∧
      ∃ k, ∀ i ≥ k, FullCut p F i (carrier (i+1) (insert (p i) S)) := by
  classical
  let _ : Fintype S := fin.fintype
  choose h hh using fun x : S => (Exceptional.named_iff x.val).mp (named x.val x.property)
  let n := univ.sup h
  let D := carrier (n+1) (insert (p n) S)
  have sub : insert (p n) S ⊆ D := subset_carrier _ _
  have fd : D.Finite := carrier_finite A.toLocalLaws _ (fin.insert _)
  have fu : {x ∈ D | Vertex n x}.Finite := fd.subset (fun _ hx => hx.1)
  have b : Base p n D fu.toFinset := by
    refine ⟨fd,carrier_closed A.toLocalLaws _ _,?_,sub (.inl rfl),?_⟩
    · apply carrier_retained A.toLocalLaws
      rintro x (rfl|hx)
      · exact .inr (.inl ⟨n,Nat.lt_succ_self _,A.marks.typed _ _ (path.marked n)⟩)
      · exact raiseKeep (Nat.le_succ_of_le (le_sup (f := h) (mem_univ ⟨x,hx⟩))) (hh ⟨x,hx⟩)
    · intro x vx
      rw [fu.mem_toFinset]
      exact ⟨fun hx => ⟨hx,vx⟩,fun hx => hx.1⟩
  exact b.cutTail co path (fun _ hx => sub (.inr hx))
    (fun _ hx => (fu.mem_toFinset.mp hx).2) Set.Subset.rfl

/-- The source-side choice in Matching. Take S to be the old cut together
with the new finite request. The finite block is chosen before any
extension of the block match is supplied. -/
theorem exists_cut_tail (co : A.order.Cofinal) (path : MarkedPath p)
    (fin : S.Finite) (named : ∀ x ∈ S, x ∉ Exceptional.unused M) :
    ∃ F : Finset (Run p), CutTail co path S F := by
  obtain ⟨F,c,_⟩ := exists_exact_cut_tail co path fin named
  exact ⟨F,c⟩

section Enumeration

open scoped Classical

variable {k : ℕ} {e : Fin k ↪ Point A p} {r : Fin k → Run p}

/-- Pass from chosen runs to the coordinates of a block match. -/
theorem point_image_eq (hr : ∀ x, point A (r x) = e x) :
    (univ.image r).image (point A) = univ.map e := by
  rw [image_image,map_eq_image]
  exact congrArg (fun f => univ.image f) (funext hr)

/-- The step witnesses for either enumeration of a matched block. -/
theorem enumerated_steps (co : A.order.Cofinal) (path : MarkedPath p)
    (hr : ∀ x, point A (r x) = e x) (part : (system co path).data.part (univ.map e)) :
    ∃ j, ∀ i ≥ j, Step (i+1) (p (i+1)) (supportAt (univ.image r) i)
      (supportAt (univ.image r) (i+1)) := by
  rw [← point_image_eq hr] at part
  obtain ⟨j,hj⟩ := block_steps co path part
  exact ⟨j,fun i hi => (hj i hi).2⟩

/-- Once the block match is chosen, any representatives of its source
enumeration can be used at every sufficiently late level. -/
theorem CutTail.enumerated (c : CutTail co path S F)
    (hr : ∀ x, point A (r x) = e x) (part : (system co path).data.part (univ.map e))
    (sub : F.image (point A) ⊆ univ.map e) :
    ∃ j, ∀ i ≥ j,
      FullCut p (univ.image r) i (continuation S p (univ.image r) i) ∧
      Step (i+1) (p (i+1)) (supportAt (univ.image r) i) (supportAt (univ.image r) (i+1)) := by
  rw [← point_image_eq hr] at part sub
  obtain ⟨j,hj⟩ := (c.enlarge sub part).cuts
  exact ⟨j,fun i hi => ⟨(hj i hi).1,(hj i hi).2.2.2⟩⟩

/-- Source side of a finite request in either direction. The chosen
block is independent of the later match, its enumeration and its runs. -/
theorem cut_request (co : A.order.Cofinal) (path : MarkedPath p)
    {P : Set M} (fin : P.Finite) (keep : ∀ x ∈ P, x ∉ Exceptional.unused M)
    (T : Finset M) (named : ∀ x ∈ T, x ∉ Exceptional.unused M) :
    ∃ B : Finset (Point A p), (system co path).data.part B ∧
      ∀ {k} {e : Fin k ↪ Point A p} {r : Fin k → Run p},
      (∀ x, point A (r x) = e x) → (system co path).data.part (univ.map e) →
      B ⊆ univ.map e → ∃ j, ∀ i ≥ j,
        FullCut p (univ.image r) i (continuation (P ∪ (T : Set M)) p (univ.image r) i) ∧
        Step (i+1) (p (i+1)) (supportAt (univ.image r) i) (supportAt (univ.image r) (i+1)) := by
  obtain ⟨F,c⟩ := exists_cut_tail co path (fin.union T.finite_toSet)
    (fun x hx => hx.elim (keep x) (named x))
  exact ⟨F.image (point A),c.block,fun hr part sub => c.enumerated hr part sub⟩

end Enumeration

open Restriction

/-- Apply S5 once the old continuation has been matched. The resulting
cut agrees on that entire continuation, including all old parameters and
the prescribed enlarged block at the last level. -/
theorem FullCut.fill_over {N : Type} [lang.Structure N] [DecidableEq N]
    {q : ℕ → N} {H : Finset (Run q)} {P : Set M}
    (cut : FullCut p F i D) (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (path : MarkedPath p) (other : MarkedPath q) (sub : P ⊆ D)
    {f : Survival.continuation P p F i → N}
    (m : (diagram (i+1) (Subtype.val : Survival.continuation P p F i → M)).Matches f)
    (ord : ∀ a, ∀ ha : InOrder a.val, f a = (e.toEquiv ⟨a.val,ha⟩).val)
    (top : ∀ a, a.val = p i → f a = q i)
    (ends : ↥(supportAt F i) ≃ ↥(supportAt H i))
    (agrees : ∀ a, ∀ ha : a.val ∈ supportAt F i, f a = (ends ⟨a.val,ha⟩).val) :
    ∃ g : D → N, Exceptional.Match A B e i D g ∧ FullCut q H i (Set.range g) ∧
      ∀ x : D, ∀ hx : x.val ∈ Survival.continuation P p F i, g x = f ⟨x.val,hx⟩ := by
  let C := Survival.continuation P p F i
  have lo : insert (p i) (P ∪ (supportAt F i : Set M)) ⊆ C := subset_carrier _ _
  have inc : C ⊆ D := cut.contains A sub
  have hit (y) (hy : y ∈ supportAt H i) : y ∈ Set.range f := by
    obtain ⟨x,hx⟩ := ends.surjective ⟨y,hy⟩
    exact ⟨⟨x.val,lo (.inr (.inr x.property))⟩,(agrees _ x.property).trans
      (congrArg Subtype.val hx)⟩
  obtain ⟨g,mg,old,cg⟩ := cut.fill A B e path other inc (carrier_closed A.toLocalLaws _ _)
    m ord (lo (.inl rfl)) (top _ rfl) (fun _ hx => lo (.inr (.inr hx)))
    (fun a ha => (agrees a ha).symm ▸ (ends ⟨a.val,ha⟩).property) hit
  exact ⟨g,mg,cg,fun x hx => old ⟨x.val,hx⟩⟩

end VCSimpler.FO.Auxiliary.Survival
