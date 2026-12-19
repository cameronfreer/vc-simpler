module

public import VCSimpler.FO.FaceWeightEdit
public import VCSimpler.FO.AuxiliaryPieces

/-! # S4 for the one-vertex extension

On the old carrier and the finite request use the existing closed-piece
lemma. A pair not covered by one of these pieces has one new input and
one old input escaping the base. Only this last case uses charging.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder Construction

variable {M : Type} [lang.Structure M] {n m : ℕ} [NeZero n] [NeZero m]
  {k : ℕ} {o : OrderLaws M} {P S : Set M} {w : M → M} {y z : M}

/-- The induced diagram on S is a closed piece at height k. Its carrier
can be infinite, and its indexing can be the original inclusion map. -/
structure Side (k : ℕ) (S : Set M) : Prop where
  closed : ClosedThrough k S
  piece : ∃ (D : Type) (f : D → M), Set.range f = S ∧ Construction.Piece k f

theorem Side.of_range {D : Type} {f : D → M} (p : Construction.Piece k f)
    (cl : ClosedThrough k (Set.range f)) : Side k (Set.range f) :=
  ⟨cl,D,f,rfl,p⟩

theorem Side.pair (s : Side k S) (lt : m < k) {a b l r} {u v : M}
    (hz : z ∈ S) (ha : Set.range a ⊆ S) (hb : Set.range b ⊆ S)
    (left : DefinedTransfer m z a l) (right : DefinedTransfer m z b r)
    (src : SetWeight (m-1) (Set.range a ∪ Set.range b) u)
    (dst : SetWeight m (Set.range l ∪ Set.range r) v) : ¬ Below u v := by
  obtain ⟨cl,D,f,rfl,p⟩ := s
  exact p.pair_weights lt cl hz ha hb left right src dst

/-- At the birth of y every defined input containing y was specified in
the request. P is the old base, and the request has domain insert y P. -/
def Requested (n : ℕ) [NeZero n] (k : ℕ) (y : M) (P : Set M) : Prop :=
  ∀ z a l, DefinedTransfer n z a l → y ∈ Set.range a →
    n < k ∧ z ∈ P ∧ Set.range a ⊆ insert y P

omit [NeZero n] in
/-- In particular no old input can acquire an output containing y. -/
theorem old_output (o : OrderLaws M) (maps : MapLaws m M) (vy : Vertex (n-1) y)
    (cl : ClosedThrough (m+1) {x | x ≠ y}) {a l}
    (tr : DefinedTransfer m z a l) (old : y ∉ Set.range a) :
    z ≠ y ∧ y ∉ Set.range l := by
  have nz := (maps.typed _ _ _ tr.1).choose_spec.1
  have ne : z ≠ y := fun eq => o.disjoint (.nodes m) (.vertices (n-1)) (by simp) z nz (eq ▸ vy)
  have sub : Set.range a ⊆ {x | x ≠ y} := fun _ hx eq => old (eq ▸ hx)
  exact ⟨ne,fun h => cl.transfer m (Nat.lt_succ_self m) _ ne _ sub _ tr.1 h rfl⟩

omit [NeZero n] in
/-- Apply the old S4 law at any level. This includes the level just
below the new vertex, where its incident weights would affect the target. -/
theorem old_pair (o : OrderLaws M) (maps : MapLaws m M) (vy : Vertex (n-1) y)
    (old : Side (m+1) {x | x ≠ y}) {a b l r} {u v : M}
    (left : DefinedTransfer m z a l) (right : DefinedTransfer m z b r)
    (ha : y ∉ Set.range a) (hb : y ∉ Set.range b)
    (src : @SetWeight M (model n y P w) (m-1) (Set.range a ∪ Set.range b) u)
    (dst : @SetWeight M (model n y P w) m (Set.range l ∪ Set.range r) v) :
    ¬ Below u v := by
  obtain ⟨nz,hl⟩ := old_output o maps vy old.closed left ha
  obtain ⟨_,hr⟩ := old_output o maps vy old.closed right hb
  have s := (Edit.setWeight n y P w (S := Set.range a ∪ Set.range b) (.inr (.inl (fun h => h.elim ha hb)))).mp src
  have t := (Edit.setWeight n y P w (S := Set.range l ∪ Set.range r) (.inr (.inl (fun h => h.elim hl hr)))).mp dst
  exact old.pair (Nat.lt_succ_self m) nz (fun _ hx eq => ha (eq ▸ hx))
    (fun _ hx eq => hb (eq ▸ hx)) left right s t

/-- If y is in the first input, either both inputs are requested or
each output contribution can be paid for by a mixed input pair. -/
theorem Bounds.new_pair (H : Bounds o n P P P w) (maps : MapLaws n M)
    (vy : Vertex (n-1) y) (req : Side k (insert y P)) (inside : Requested n k y P)
    {a b l r} {u v : M} (left : DefinedTransfer n z a l) (right : DefinedTransfer n z b r)
    (ha : y ∈ Set.range a)
    (src : @SetWeight M (model n y P w) (n-1) (Set.range a ∪ Set.range b) u)
    (dst : @SetWeight M (model n y P w) n (Set.range l ∪ Set.range r) v) :
    ¬ Below u v := by
  have ne : n ≠ n-1 := by have := NeZero.pos n; omega
  have t := (Edit.setWeight n y P w (.inl ne)).mp dst
  obtain ⟨lt,hz,sub⟩ := inside z _ _ left ha
  by_cases hb : Set.range b ⊆ insert y P
  · have s := (Edit.setWeight n y P w (.inr (.inr (Set.union_subset sub hb)))).mp src
    exact req.pair lt (.inr hz) sub hb left right s t
  have old : y ∉ Set.range b := fun h => hb (inside z _ _ right h).2.2
  have out : ¬ Set.range b ⊆ P := fun h => hb (h.trans (Set.subset_insert _ _))
  have sl : Set.range l ⊆ P := by
    rintro _ ⟨j,rfl⟩
    have vl : Vertex n (l j) := (((maps.defined_iff o).mp left).2.2.1 j)
    have mem := req.closed.transfer n lt z (.inr hz) a sub l left.1 (Set.mem_range_self j)
    exact mem.resolve_left (fun eq => o.disjoint (.vertices n) (.vertices (n-1))
      (by simpa using ne) (l j) vl (eq ▸ vy))
  obtain ⟨x,hx,hp,gt⟩ := H.dominates hz right out sl t
  have vx : Vertex (n-1) x := by
    obtain ⟨j,rfl⟩ := hx
    exact (maps.typed _ _ _ right.1).choose_spec.2.2.1.2.1 j
  have mx := Edit.mixed n y P w (x := x) ⟨vx,fun eq => old (eq ▸ hx),hp⟩
  exact fun uv => src.2 _ (.inr ⟨y,.inl ha,x,.inr hx,mx⟩) (o.trans _ _ _ uv gt)

/-- The map weight law at the source level, with no size bound on the
original vertices or on the set of original edges. -/
theorem Bounds.mapWeights (H : Bounds o n P P P w) (maps : MapLaws n M)
    (vy : Vertex (n-1) y) (old : Side (n+1) {x | x ≠ y})
    (req : Side k (insert y P)) (inside : Requested n k y P) :
    @MapWeightLaws n _ M (model n y P w) := by
  intro z a b l r left right u v src dst
  have da := (Edit.defined n y P w z a l).mp left
  have db := (Edit.defined n y P w z b r).mp right
  by_cases ha : y ∈ Set.range a
  · exact H.new_pair maps vy req inside da db ha src dst
  by_cases hb : y ∈ Set.range b
  · rw [Set.union_comm] at src dst
    exact H.new_pair maps vy req inside db da hb src dst
  exact old_pair o maps vy old da db ha hb src dst

/-- At every other source level both inputs avoid the new vertex by
sort disjointness. Closure of the old carrier handles both outputs. -/
theorem mapWeights_other (o : OrderLaws M) (maps : MapLaws m M) (vy : Vertex (n-1) y)
    (old : Side (m+1) {x | x ≠ y}) (ne : m ≠ n) (P : Set M) (w : M → M) :
    @MapWeightLaws m _ M (model n y P w) := by
  intro z a b l r left right u v src dst
  have avoid (a r) (d : DefinedTransfer m z a r) : y ∉ Set.range a := by
    rintro ⟨j,eq⟩
    have vj := (maps.typed _ _ _ d.1).choose_spec.2.2.1.2.1 j
    have diff : m-1 ≠ n-1 := by have := NeZero.pos m; have := NeZero.pos n; omega
    exact o.disjoint (.vertices (m-1)) (.vertices (n-1)) (by simpa using diff) _ vj (eq ▸ vy)
  have da := (Edit.defined n y P w z a l).mp left
  have db := (Edit.defined n y P w z b r).mp right
  exact old_pair o maps vy old da db (avoid _ _ da) (avoid _ _ db) src dst

end VCSimpler.FO.Auxiliary.FaceWeight
