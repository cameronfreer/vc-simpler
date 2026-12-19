module

public import VCSimpler.FO.FaceWeightFull

/-! # Finite laws after adding a single node

The vertices are all old. For a fixed node, one closed piece contains
the inputs of every defined transfer there, including when the node is new.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder Construction Restriction

variable {A M : Type} [lang.Structure A] [lang.Structure M] {n : ℕ} [NeZero n]
  {f : A → M} {I U X : Type} [Finite I] [Finite U] [Finite X]
  {q : ExtensionRequest I U X} {g : (U ⊕ X) ⊕ Unit → M}

/-- A defined transfer selected outside the old carrier comes from the
request, so its symbol is within the request height. -/
theorem FromPieces.off_left (sides : FromPieces n f q g) (legal : q.Legal MapBlockLaws)
    {z : M} (off : z ∉ Set.range f) {a r} (d : DefinedTransfer n z a r) :
    n < q.height ∧ z ∈ Set.range g ∧ Set.range a ⊆ Set.range g ∧ Set.range r ⊆ Set.range g := by
  rcases sides _ _ _ d with l | h
  · obtain ⟨w, _, _, eq, _⟩ := FromSide.tr l
    exact (off ⟨w, eq.symm⟩).elim
  have lt : n < q.height := by
    obtain ⟨_, _, tr⟩ := h
    exact (transferSymbol_mem_iff _ _).mp (Diagram.symbol_mem legal.symbols tr)
  let _ := q.full.model
  obtain ⟨w, b, t, rfl, rfl, rfl, _⟩ := FromSide.tr h
  exact ⟨lt, Set.mem_range_self w, Set.range_comp_subset_range b g,
    Set.range_comp_subset_range t g⟩

/-- The selector alone determines which side supplies the block and weight
laws. In particular, every defined input at a new node is requested. -/
theorem FromPieces.node_transport (sides : FromPieces n f q g)
    (legal : q.Legal MapBlockLaws) (vertices : ∀ m x, Vertex m x → x ∈ Set.range f)
    (o : OrderLaws M) (typing : RowTyping M) (maps : MapLaws n M)
    (orig : Side (n+1) (Set.range f)) (req : Side q.height (Set.range g)) :
    MapBlockLaws n M ∧ MapWeightLaws n M := by
  have select {z : M} {a r} (d : DefinedTransfer n z a r) :
      ∃ k S, Side k S ∧ n < k ∧ z ∈ S ∧
        ∀ b t, DefinedTransfer n z b t → Set.range b ⊆ S := by
    by_cases hz : z ∈ Set.range f
    · refine ⟨_, _, orig, Nat.lt_succ_self n, hz, ?_⟩
      rintro b t tr _ ⟨j, rfl⟩
      exact vertices (n-1) _ ((maps.typed _ _ _ tr.1).choose_spec.2.2.1.2.1 j)
    obtain ⟨lt, mem, _⟩ := sides.off_left legal hz d
    exact ⟨_, _, req, lt, mem, fun _ _ tr => (sides.off_left legal hz tr).2.2.1⟩
  constructor
  · intro z t s a r hs ht tr light
    obtain ⟨k, S, side, lt, hz, inputs⟩ := select (tr 0)
    obtain ⟨closed, D, p, rfl, piece⟩ := side
    exact piece.blocks_of (finiteOrder o (n+1)) typing lt (Nat.lt_succ_self n) closed hz
      (fun i j => inputs _ _ (tr i) (Set.mem_range_self j)) hs ht tr light
  · intro z a b l r da db u v src dst
    obtain ⟨k, S, side, lt, hz, inputs⟩ := select da
    exact side.pair lt hz (inputs _ _ da) (inputs _ _ db) da db src dst

/-- Adding one node preserves all unmarked finite laws at every height.
The ambient weights and the two placements are unchanged. -/
theorem one_node_full {i : ℕ}
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (left : ∀ h, (diagram h (id : A → A)).Matches f)
    (ran : Set.range f = {x | x ≠ g (.inr ())})
    (legal : q.Legal MapBlockLaws) (sort : q.sort (.inr ()) = .nodes i)
    (right : q.full.Matches g) (sides : ∀ n [NeZero n], FromPieces n f q g)
    (rows : RowsFromPieces f q g)
    (o : OrderLaws M) (nodes : NodeLaws M) (W : WeightLaws M)
    (maps : ∀ m [NeZero m], MapLaws m M) :
    ∀ h, FiniteLaws h M MapBlockLaws := by
  have fresh : Node i (g (.inr ())) := by
    have t := right.inSort (legal.sorts (.inr ()))
    rw [sort] at t
    exact t
  have vertices (m : ℕ) (x : M) (vx : Vertex m x) : x ∈ Set.range f := by
    rw [ran]
    exact fun eq => o.disjoint (.vertices m) (.nodes i) (by simp) x vx (eq ▸ fresh)
  have orig (h) : Side h (Set.range f) :=
    Side.of_match o nodes W maps (old h) (left h)
  have req : Side q.height (Set.range g) := by
    let _ := q.full.model
    exact Side.of_match o nodes W maps legal.full (request_match legal right)
  have typing := rows.typing old left legal right o
  have tables : TableLaws admitted M := by
    intro m k nz bound x t ht light
    apply (orig m).table o le_rfl bound x t ht light
    exact Set.range_subset_iff.mpr fun j => vertices _ _ (light.1 j)
  have transport (m : ℕ) [NeZero m] :=
    (sides m).node_transport legal vertices o typing (maps m) (orig (m+1)) req
  exact fun h => ⟨finiteOrder o h, nodes, W, typing, tables, fun m _ _ => maps m,
    fun m _ _ => (transport m).2, fun m _ _ => (transport m).1⟩

end VCSimpler.FO.Auxiliary.FaceWeight
