module

public import VCSimpler.FO.FaceWeightPlacement
public import VCSimpler.FO.AuxiliaryMixed

/-! # Installing the weights for a legal one-vertex request

The two diagrams are given by their realizations in the provisional
paste. Any defined transfer is inherited from one of its two sides.
Undefined mixed inputs impose no constraint. The old placements and
the full requested diagram are still realized after the change.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder Construction Restriction

variable {A M : Type} [lang.Structure A] [lang.Structure M] {n : ℕ} [NeZero n]
  {f : A → M} {y : M} {P : Set M}

theorem Edit.matches {D : Type} {d : Diagram D} {g : D → M} (n : ℕ) (w : M → M)
    (h : d.Matches g) (side : y ∉ Set.range g ∨ Set.range g ⊆ insert y P) :
    letI := model n y P w
    d.Matches g := by
  refine ⟨h.1,fun s a => (Edit.on_side n y P w s.val.2 (g ∘ a) ?_).trans (h.2 s a)⟩
  have sub := Set.range_comp_subset_range a g
  exact side.imp (fun off hy => off (sub hy)) (fun inc => sub.trans inc)

variable {I U X : Type} [Finite I] [Finite U] [Finite X]
  {q : ExtensionRequest I U X} {g : (U ⊕ X) ⊕ Unit → M}

theorem request_match (legal : q.Legal MapBlockLaws) (right : q.full.Matches g) :
    letI := q.full.model
    (diagram q.height (id : (U ⊕ X) ⊕ Unit → _)).Matches g := by
  let _ := q.full.model
  rw [← eq_diagram legal.symbols q.full.matches_id]
  exact right

omit [lang.Structure M] [Finite I] [Finite U] [Finite X] in
theorem request_range (g : (U ⊕ X) ⊕ Unit → M) :
    Set.range g = insert (g (.inr ())) (Set.range (g ∘ (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit))) := by
  ext x
  constructor
  · rintro ⟨u | ⟨⟩,rfl⟩
    · exact .inr (Set.mem_range_self u)
    · exact .inl rfl
  · rintro (rfl | ⟨u,rfl⟩)
    · exact Set.mem_range_self (f := g) (.inr ())
    · exact Set.mem_range_self (f := g) (.inl u)

/-- The only possible sources of defined transfers in the pasted structure. -/
def FromPieces (n : ℕ) [NeZero n] (f : A → M) (q : ExtensionRequest I U X)
    (g : (U ⊕ X) ⊕ Unit → M) : Prop :=
  ∀ z a r, DefinedTransfer n z a r →
    FromSide f (transferSymbol n) (transferPack n z a r) ∨
    (letI := q.full.model
     FromSide g (transferSymbol n) (transferPack n z a r))

theorem FromPieces.requested (sides : FromPieces n f q g) (legal : q.Legal MapBlockLaws)
    (off : y ∉ Set.range f) (domain : Set.range g = insert y P) (o : OrderLaws M)
    (maps : MapLaws n M) (vy : Vertex (n-1) y) : Requested n q.height y P := by
  intro z a r d hy
  rcases sides _ _ _ d with l | h
  · obtain ⟨_,b,_,_,rfl,_⟩ := FromSide.tr l
    exact (off (Set.range_comp_subset_range b f hy)).elim
  have lt : n < q.height := by
    obtain ⟨_,_,tr⟩ := h
    exact (transferSymbol_mem_iff _ _).mp (Diagram.symbol_mem legal.symbols tr)
  have nz := (maps.typed _ _ _ d.1).choose_spec.1
  have ne : z ≠ y := fun eq => o.disjoint (.nodes n) (.vertices (n-1)) (by simp) z nz (eq ▸ vy)
  let _ := q.full.model
  obtain ⟨u,b,_,rfl,rfl,_⟩ := FromSide.tr h
  have mem : g u ∈ insert y P := domain ▸ Set.mem_range_self u
  exact ⟨lt,mem.resolve_left ne,domain ▸ Set.range_comp_subset_range b g⟩

/-- The mixed-weight step for an actual legal S5 diagram in the existing
language. All new order values are chosen in the old order. -/
theorem one_vertex_request {J : Type} {path : A} {original : Set A}
    (birth : Births n path original) (tags : Tags n path original J)
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (left : ∀ h, (diagram h (id : A → A)).Matches f)
    (ran : Set.range f = {x | x ≠ g (.inr ())})
    (legal : q.Legal MapBlockLaws) (sort : q.sort (.inr ()) = .vertices (n-1))
    (right : q.full.Matches g) (sides : FromPieces n f q g)
    (o : OrderLaws M) (nodes : NodeLaws M) (W : WeightLaws M) (typing : RowTyping M)
    (maps : ∀ m [NeZero m], MapLaws m M) :
    let y := g (.inr ())
    let P := Set.range (g ∘ (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit))
    ∃ w : M → M, Bounds o n P P P w ∧
      (letI := model n y P w
       WeightLaws M ∧ (∀ m [NeZero m], MapWeightLaws m M) ∧ q.full.Matches g ∧
         ∀ h, (diagram h (id : A → A)).Matches f) := by
  let y := g (.inr ())
  let P := Set.range (g ∘ (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit))
  have domain : Set.range g = insert y P := request_range g
  have vy : Vertex (n-1) y := by
    have t := right.inSort (legal.sorts (.inr ()))
    rw [sort] at t
    exact t
  have off : y ∉ Set.range f := by rw [ran]; exact fun h => h rfl
  have inside := sides.requested legal off domain o (maps n) vy
  let _ := q.full.model
  have matchG := request_match legal right
  obtain ⟨w,H,S2,S4⟩ := one_vertex_of_match birth tags old left ran legal.full matchG domain
    o nodes W typing maps vy inside
  exact ⟨w,H,S2,S4,Edit.matches n w right (.inr domain.le),
    fun h => Edit.matches n w (left h) (.inl off)⟩

end VCSimpler.FO.Auxiliary.FaceWeight
