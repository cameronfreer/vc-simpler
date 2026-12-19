module

public import VCSimpler.FO.FaceWeightRows

/-! # All unmarked finite laws after a one-vertex request

The order and the two placements survive the weight edit. In the edited
structure the placements give closed pieces, rows are inherited, and
every light family stays on a single side. The same choice of weights
therefore works at every height.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder Restriction

variable {A M : Type} [lang.Structure A] [lang.Structure M] {n : ℕ} [NeZero n]
  {f : A → M} {I U X : Type} [Finite I] [Finite U] [Finite X]
  {q : ExtensionRequest I U X} {g : (U ⊕ X) ⊕ Unit → M}

omit [Finite I] [Finite U] [Finite X] in
theorem FromPieces.edit (sides : FromPieces n f q g) (y : M) (P : Set M) (w : M → M) :
    letI := model n y P w
    FromPieces n f q g :=
  fun z a r h => sides z a r ((Edit.defined n y P w z a r).mp h)

omit [NeZero n] in
/-- Recover both the ambient vertex sort and the height needed for
tables involving it from the legal request. -/
theorem request_vertex (legal : q.Legal MapBlockLaws)
    (sort : q.sort (.inr ()) = .vertices (n-1)) (right : q.full.Matches g) :
    Vertex (n-1) (g (.inr ())) ∧ n ≤ q.height := by
  let _ := q.full.model
  have v := legal.sorts (.inr ())
  rw [sort] at v
  have lt := Diagram.vertex_bound legal.symbols v
  exact ⟨right.inSort v,by omega⟩

/-- Assemble all heights on a separated paste once the weight inequalities
hold. Closure, row typing, and the constraint on new inputs follow from
the two matching diagrams and the sources of positive relations. -/
theorem Separated.finiteLaws
    (sep : Separated n (g (.inr ())) (Set.range (g ∘ (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit))))
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (left : ∀ h, (diagram h (id : A → A)).Matches f)
    (ran : Set.range f = {x | x ≠ g (.inr ())})
    (legal : q.Legal MapBlockLaws) (sort : q.sort (.inr ()) = .vertices (n-1))
    (right : q.full.Matches g) (sides : FromPieces n f q g) (rows : RowsFromPieces f q g)
    (o : OrderLaws M) (nodes : NodeLaws M) (W : WeightLaws M)
    (maps : ∀ m [NeZero m], MapLaws m M)
    (mw : ∀ m [NeZero m], MapWeightLaws m M) :
    ∀ h, FiniteLaws h M MapBlockLaws := by
  let y := g (.inr ())
  let P := Set.range (g ∘ (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit))
  obtain ⟨vy,nk⟩ := request_vertex legal sort right
  have off : y ∉ Set.range f := by rw [ran]; exact fun h => h rfl
  have inside := sides.requested legal off (request_range g) o (maps n) vy
  have typing := rows.typing old left legal right o
  have orig (h) : Side h {x | x ≠ y} := by
    rw [← ran]
    exact Side.of_match o nodes W maps (old h) (left h)
  have req : Side q.height (insert y P) := by
    rw [← request_range g]
    let _ := q.full.model
    exact Side.of_match o nodes W maps legal.full (request_match legal right)
  intro h
  exact ⟨finiteOrder o h,nodes,W,typing,sep.tables o vy orig req nk,
    fun m _ _ => maps m,fun m _ _ => mw m,
    fun m _ _ => sep.blocks o vy typing maps orig req inside m⟩

/-- A single mixed-weight assignment gives all unmarked finite laws,
retaining the full order and both placements. Neither provisional row
typing nor any provisional table, block, or map-weight law is required. -/
theorem one_vertex_full {J : Type} {path : A} {original : Set A}
    (birth : Births n path original) (tags : Tags n path original J)
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (left : ∀ h, (diagram h (id : A → A)).Matches f)
    (ran : Set.range f = {x | x ≠ g (.inr ())})
    (legal : q.Legal MapBlockLaws) (sort : q.sort (.inr ()) = .vertices (n-1))
    (right : q.full.Matches g) (sides : FromPieces n f q g) (rows : RowsFromPieces f q g)
    (o : OrderLaws M) (nodes : NodeLaws M) (W : WeightLaws M)
    (maps : ∀ m [NeZero m], MapLaws m M) :
    let y := g (.inr ())
    let P := Set.range (g ∘ (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit))
    ∃ w : M → M, Bounds o n P P P w ∧
      (letI := model n y P w
       OrderLaws M ∧ (∀ h, FiniteLaws h M MapBlockLaws) ∧ q.full.Matches g ∧
         ∀ h, (diagram h (id : A → A)).Matches f) := by
  let y := g (.inr ())
  let P := Set.range (g ∘ (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit))
  have typing := rows.typing old left legal right o
  obtain ⟨w,H,W',mw,right',left'⟩ := one_vertex_request birth tags old left ran legal sort
    right sides o nodes W typing maps
  have sep := H.separated (request_vertex legal sort right).1 W
  have sides' := sides.edit y P w
  have rows' := rows.edit n y P w
  have o' := Edit.order n y P w o
  have nodes' := Edit.nodes n y P w nodes
  have maps' (m : ℕ) [NeZero m] := Edit.maps n y P w (maps m)
  refine ⟨w,H,o',?_,right',left'⟩
  let _ := model n y P w
  exact sep.finiteLaws old left' ran legal sort right' sides' rows' o' nodes' W' maps' mw

end VCSimpler.FO.Auxiliary.FaceWeight
