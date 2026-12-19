module

public import VCSimpler.FO.FaceWeight
public import VCSimpler.FO.AuxiliaryOnePoint

/-! # Charging from the old carrier and the actual request diagrams

Read the birth and tag data on the old carrier. Only the new inputs
need to be treated separately, and all their specified outputs lie in
the finite request. The old structure may have any cardinality.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder Restriction

variable {A D M : Type} [lang.Structure A] [lang.Structure D] [lang.Structure M]
  {n : ℕ} [NeZero n] {k : ℕ} {y : M} {P : Set M} {f : A → M} {g : D → M}

/-- Read the finite laws on a matching copy of the entire source. -/
theorem piece_of_match (src : FiniteLaws k A MapBlockLaws)
    (mf : (diagram k (id : A → A)).Matches f) : Construction.Piece k f := by
  have cl : ClosedThrough k (Set.range (id : A → A)) := by
    rw [Set.range_id]
    exact ⟨fun _ _ _ _ _ _ => trivial,fun _ _ _ _ _ _ _ _ _ => Set.subset_univ _,
      fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ _ => trivial,fun _ _ _ _ _ _ _ _ => trivial⟩
  have L := finiteLaws_of_finite src Function.injective_id cl
  rw [eq_diagram rfl mf] at L
  exact ⟨mf.1,L⟩

/-- A matching placement of a diagram carrying its own S1–S4 laws is a
closed piece. This uses no extension axiom on the provisional structure. -/
theorem Side.of_match (o : OrderLaws M) (nodes : NodeLaws M) (W : WeightLaws M)
    (maps : ∀ m [NeZero m], MapLaws m M)
    (src : FiniteLaws k A MapBlockLaws) (mf : (diagram k (id : A → A)).Matches f) :
    Side k (Set.range f) := by
  have p := piece_of_match src mf
  exact Side.of_range p
    (closed_of_unique (fun i _ => o.singleton i) nodes W (fun i _ _ => maps i) p.finite)

/-- Finite charges survive a one-vertex placement. Old charges are pushed
forward along the inclusion. All requested outputs on new inputs may be
charged to the fresh vertex. -/
theorem chargeable_of_match (o : OrderLaws M) (maps : MapLaws n M) (vy : Vertex (n-1) y)
    (mf : (diagram (n+1) (id : A → A)).Matches f) (ran : Set.range f = {x | x ≠ y})
    (cl : ClosedThrough (n+1) {x | x ≠ y}) (fp : P.Finite)
    (req : ClosedThrough k (insert y P)) (inside : Requested n k y P)
    (old : ∀ z : A, Chargeable n z) (z : M) : Chargeable n z := by
  by_cases nz : z = y
  · refine ⟨fun _ => ∅,fun _ => Set.finite_empty,?_⟩
    intro a r d
    have node := (maps.typed _ _ _ d.1).choose_spec.1
    exact (o.disjoint (.nodes n) (.vertices (n-1)) (by simp) z node (nz ▸ vy)).elim
  obtain ⟨u,rfl⟩ := (show z ∈ Set.range f by rw [ran]; exact nz)
  obtain ⟨K,fk,hit⟩ := old u
  let L (x : M) := ⋃ a ∈ f ⁻¹' {x}, f '' K a
  have small (x) : (L x).Finite :=
    ((Set.finite_singleton x).preimage mf.1.injOn).biUnion fun a _ => (fk a).image f
  refine ⟨fun x => L x ∪ insert y P,fun x => (small x).union (fp.insert y),?_⟩
  intro a r d v hv
  by_cases hy : y ∈ Set.range a
  · obtain ⟨lt,hz,sub⟩ := inside _ _ _ d hy
    exact ⟨y,hy,.inr (req.transfer _ lt _ (.inr hz) _ sub _ d.1 hv)⟩
  have hr := (old_output o maps vy cl d hy).2
  have sub {ι : Type} (b : ι → M) (h : y ∉ Set.range b) : Set.range b ⊆ Set.range f := by
    rw [ran]
    exact fun _ hx eq => h (eq ▸ hx)
  obtain ⟨a,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp (sub a hy)
  obtain ⟨r,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp (sub r hr)
  have tr := (Restriction.defined_iff mf.1 (Nat.lt_succ_self n) u a r).mpr d
  rw [← eq_diagram rfl mf] at tr
  have prev : DefinedTransfer n u a r :=
    (Restriction.defined_iff Function.injective_id (Nat.lt_succ_self n) u a r).mp tr
  obtain ⟨j,rfl⟩ := hv
  obtain ⟨x,⟨i,rfl⟩,mem⟩ := hit a r prev _ (Set.mem_range_self j)
  exact ⟨_,Set.mem_range_self i,.inl (Set.mem_biUnion (show a i ∈ f ⁻¹' {f (a i)} from rfl)
    (Set.mem_image_of_mem f mem))⟩

/-- Direct version with the original tag and birth data on A and an
independent finite request D. The input diagrams need only satisfy the
unmarked finite laws through their own heights. -/
theorem one_vertex_of_match {I : Type} {path : A} {original : Set A} [Finite D]
    (birth : Births n path original) (tags : Tags n path original I)
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (left : ∀ h, (diagram h (id : A → A)).Matches f) (ran : Set.range f = {x | x ≠ y})
    (request : FiniteLaws k D MapBlockLaws)
    (right : (diagram k (id : D → D)).Matches g) (domain : Set.range g = insert y P)
    (o : OrderLaws M) (nodes : NodeLaws M) (W : WeightLaws M) (typing : RowTyping M)
    (maps : ∀ m [NeZero m], MapLaws m M) (vy : Vertex (n-1) y) (inside : Requested n k y P) :
    ∃ w : M → M, Bounds o n P P P w ∧ @WeightLaws M (model n y P w) ∧
      ∀ m [nz : NeZero m], @MapWeightLaws m nz M (model n y P w) := by
  have side (h) : Side h {x | x ≠ y} := by
    rw [← ran]
    exact Side.of_match o nodes W maps (old h) (left h)
  have req : Side k (insert y P) := by
    rw [← domain]
    exact Side.of_match o nodes W maps request right
  have fp : P.Finite := (Set.finite_range g).subset (by rw [domain]; exact Set.subset_insert _ _)
  have charges := chargeable_of_match o (maps n) vy (left _) ran (side _).closed fp req.closed
    inside (birth.chargeable tags ((old (n+1)).maps n (Nat.lt_succ_self n)))
  obtain ⟨w,H⟩ := exists_bounds o W typing (maps n) fp fp fp (fun z _ => charges z)
  refine ⟨w,H,H.weights vy W,?_⟩
  intro m nz
  by_cases eq : m = n
  · subst m
    exact H.mapWeights (maps n) vy (side _) req inside
  exact mapWeights_other o (maps m) vy (side _) eq P w

end VCSimpler.FO.Auxiliary.FaceWeight
