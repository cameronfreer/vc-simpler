module

public import VCSimpler.FO.AuxiliaryMapWeights

/-! # Charging output vertices to input vertices

For a fixed node, charge each output vertex to some vertex of its input
edge. The number of different vertices charged to one input vertex must be
finite. The number of edges using that vertex can be arbitrary.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder

variable {M : Type} [lang.Structure M] {n : ℕ} [NeZero n] {z : M}

/-- Each input vertex pays for a finite set of possible output vertices. -/
def Chargeable (n : ℕ) [NeZero n] (z : M) : Prop :=
  ∃ K : M → Set M, (∀ x, (K x).Finite) ∧
    ∀ a r, DefinedTransfer n z a r → ∀ y ∈ Set.range r, ∃ x ∈ Set.range a, y ∈ K x

/-- All outputs on a given input vertex set, including all listings. -/
def outputs (n : ℕ) [NeZero n] (z : M) (S : Set M) : Set M :=
  {y | ∃ a r, DefinedTransfer n z a r ∧ Set.range a ⊆ S ∧ y ∈ Set.range r}

/-- S4 uniqueness up to permutation suffices even in an infinite structure. -/
theorem outputs_finite (maps : MapLaws n M) (z : M) {S : Set M} (fin : S.Finite) :
    (outputs n z S).Finite := by
  let _ := fin.to_subtype
  let U (a : Fin (width n) → S) : Set M :=
    {x | ∃ r, DefinedTransfer n z (Subtype.val ∘ a) r ∧ x ∈ Set.range r}
  have fu (a) : (U a).Finite := by
    by_cases ex : ∃ r, DefinedTransfer n z (Subtype.val ∘ a) r
    · obtain ⟨r,d⟩ := ex
      apply (Set.finite_range r).subset
      rintro _ ⟨s,e,j,rfl⟩
      obtain ⟨τ,rfl⟩ := maps.unique _ _ _ _ d.1 e.1
      exact Set.mem_range_self (τ j)
    · exact Set.finite_empty.subset (by rintro x ⟨r,d,_⟩; exact (ex ⟨r,d⟩).elim)
  apply (Set.finite_iUnion fu).subset
  rintro y ⟨a,r,d,sub,hy⟩
  exact Set.mem_iUnion.mpr ⟨fun j => ⟨a j,sub (Set.mem_range_self j)⟩,r,d,hy⟩

/-- A birth request contains all vertices of every edge added at that birth.
For an off-path node the relevant original inputs were already present
when the node was added. Neither statement needs a bound on the number of
later vertices or on the total number of requests. -/
structure Births (n : ℕ) [NeZero n] (path : M) (original : Set M) where
  request : M → Set M
  finite : ∀ x, (request x).Finite
  added : ∀ a t, MapClause.EdgeAt n a t → ¬ Set.range a ⊆ original →
    ∃ x ∈ Set.range a, Set.range a ⊆ request x
  off_path : ∀ z, z ≠ path → ∀ a r, DefinedTransfer n z a r → Set.range a ⊆ original →
    Set.range a ⊆ request z

variable {path : M} {original : Set M}

/-- The path transports the same tags. Only the input tagging needs to
be injective. The other output positions form one finite set. -/
structure Tags (n : ℕ) [NeZero n] (path : M) (original : Set M) (I : Type) where
  src : I → M
  dst : I → M
  inj : Function.Injective src
  common : Set M
  finite : common.Finite
  carries : ∀ a r, DefinedTransfer n path a r → Set.range a ⊆ original →
    ∀ y ∈ Set.range r, y ∈ common ∨ ∃ i, src i ∈ Set.range a ∧ dst i = y

/-- One finite output set per vertex on the path, accounting also for
tags that occur in arbitrarily many original edges. -/
theorem Tags.cover {I : Type} (t : Tags n path original I) :
    ∃ K : M → Set M, (∀ x, (K x).Finite) ∧
      ∀ a r, DefinedTransfer n path a r → Set.range a ⊆ original →
        ∀ y ∈ Set.range r, ∃ x ∈ Set.range a, y ∈ K x := by
  let tagged (x : M) := {y | ∃ i, t.src i = x ∧ t.dst i = y}
  have small (x) : (tagged x).Subsingleton := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact congrArg t.dst (t.inj (hi.trans hj.symm))
  refine ⟨fun x => t.common ∪ tagged x,fun x => t.finite.union (small x).finite,?_⟩
  intro a r d orig y hy
  rcases t.carries a r d orig y hy with h | ⟨i,hi,rfl⟩
  · let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos _)⟩
    exact ⟨_,Set.mem_range_self j,.inl h⟩
  · exact ⟨_,hi,.inr ⟨i,rfl,rfl⟩⟩

/-- The three sources of charges are birth requests of vertices, birth
requests of off-path nodes, and the original path with its fixed tags. -/
theorem Births.chargeable {I : Type} (b : Births n path original) (t : Tags n path original I)
    (maps : MapLaws n M) (z : M) : Chargeable n z := by
  obtain ⟨K,fin,hit⟩ := t.cover
  let U (x : M) := outputs n z (b.request x)
  have fu (x) : (U x).Finite := outputs_finite maps z (b.finite x)
  refine ⟨fun x => U x ∪ U z ∪ K x,fun x => ((fu x).union (fu z)).union (fin x),?_⟩
  intro a r d y hy
  by_cases orig : Set.range a ⊆ original
  · by_cases eq : z = path
    · subst z
      obtain ⟨x,hx,h⟩ := hit a r d orig y hy
      exact ⟨x,hx,.inr h⟩
    · let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos _)⟩
      exact ⟨_,Set.mem_range_self j,.inl (.inr ⟨a,r,d,b.off_path z eq a r d orig,hy⟩)⟩
  obtain ⟨u,_,_,input,_⟩ := maps.typed _ _ _ d.1
  obtain ⟨x,hx,sub⟩ := b.added a u input.1 orig
  exact ⟨x,hx,.inl (.inl ⟨a,r,d,sub,hy⟩)⟩

/-- Move charges on base vertices to every outside vertex of the input.
The union also covers all the finitely many nodes of the new request. -/
theorem outside_cover {Z P : Set M} (fz : Z.Finite) (fp : P.Finite)
    (charges : ∀ z ∈ Z, Chargeable n z) :
    ∃ K : M → Set M, (∀ x, (K x).Finite) ∧
      ∀ z ∈ Z, ∀ a r, DefinedTransfer n z a r → ¬ Set.range a ⊆ P →
        ∀ y ∈ Set.range r, ∃ x ∈ Set.range a, x ∉ P ∧ y ∈ K x := by
  choose C fc hit using fun z : Z => charges z z.property
  let _ := fz.to_subtype
  let K (x : M) := ⋃ z : Z, ⋃ w ∈ insert x P, C z w
  refine ⟨K,fun x => Set.finite_iUnion fun z =>
    (fp.insert x).biUnion fun w _ => fc z w,?_⟩
  intro z hz a r d out y hy
  obtain ⟨w,hw,t⟩ := hit ⟨z,hz⟩ a r d y hy
  obtain ⟨x,hx,ne,mem⟩ : ∃ x ∈ Set.range a, x ∉ P ∧ w ∈ insert x P := by
    by_cases h : w ∈ P
    · obtain ⟨x,hx,hp⟩ := Set.not_subset.mp out
      exact ⟨x,hx,hp,.inr h⟩
    · exact ⟨w,hw,h,.inl rfl⟩
  exact ⟨x,hx,ne,Set.mem_iUnion.mpr ⟨⟨z,hz⟩,Set.mem_biUnion mem t⟩⟩

end VCSimpler.FO.Auxiliary.FaceWeight
