module

public import VCSimpler.FO.FaceWeightCharge

/-! # Birth requests in a union of embedded stages

The request at a point is the exact image of its request in any stage
containing it. Each edge test or transfer can be reflected in a single
stage containing all its parameters.
-/

@[expose] public section
namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder UnsignedCode

variable {M : Type} [lang.Structure M] {n : ℕ} [NeZero n]

/-- A finite cover condition suffices to inherit the birth requests.
For an edge the stage includes the row parameter as well as the input.
For a transfer it includes the node and both listings. -/
theorem Births.of_cover (ι : Type*) {A : ι → Type} [∀ i, lang.Structure (A i)]
    (f : ∀ i, A i ↪[lang] M) {p : M} {path : ∀ i, A i}
    (hp : ∀ i, p = f i (path i)) {original : Set M} {base : ∀ i, Set (A i)}
    (ho : ∀ i, base i = f i ⁻¹' original)
    (b : ∀ i, Births n (path i) (base i))
    (cover : ∀ S : Set M, S.Finite → ∃ i, S ⊆ Set.range (f i))
    (req : M → Set M) (req_eq : ∀ i a, req (f i a) = f i '' (b i).request a) :
    ∃ b' : Births n p original, b'.request = req := by
  refine ⟨⟨req,?_,?_,?_⟩,rfl⟩
  · intro x
    obtain ⟨i,sub⟩ := cover {x} (Set.finite_singleton x)
    obtain ⟨a,rfl⟩ := sub (Set.mem_singleton x)
    rw [req_eq]
    exact ((b i).finite a).image (f i)
  · intro a t edge outside
    obtain ⟨i,sub⟩ := cover (insert t (Set.range a)) ((Set.finite_range a).insert t)
    obtain ⟨u,rfl⟩ := sub (Set.mem_insert t _)
    have ha : Set.range a ⊆ Set.range (f i) := (Set.subset_insert _ _).trans sub
    obtain ⟨a',rfl⟩ := Set.range_subset_range_iff_exists_comp.mp ha
    have back : MapClause.EdgeAt n a' u :=
      ((f i).map_rel (ForRule.tableSymbol .factorial n)
        (ForRule.pack .factorial (fun _ : Fin n => a') u u)).mp
          ((MapClause.realize_edge n (f i) a' u).mpr edge)
    rw [Set.range_comp,Set.image_subset_iff,← ho i] at outside
    obtain ⟨x,hx,hit⟩ := (b i).added a' u back outside
    rw [Set.range_comp]
    refine ⟨f i x,Set.mem_image_of_mem (f i) hx,?_⟩
    rw [req_eq]
    exact Set.image_mono hit
  · intro z ne a r d orig
    obtain ⟨i,sub⟩ := cover (insert z (Set.range a ∪ Set.range r))
      (((Set.finite_range a).union (Set.finite_range r)).insert z)
    obtain ⟨w,rfl⟩ := sub (Set.mem_insert z _)
    have both : Set.range a ∪ Set.range r ⊆ Set.range (f i) :=
      (Set.subset_insert _ _).trans sub
    obtain ⟨a',rfl⟩ := Set.range_subset_range_iff_exists_comp.mp (Set.union_subset_iff.mp both).1
    obtain ⟨r',rfl⟩ := Set.range_subset_range_iff_exists_comp.mp (Set.union_subset_iff.mp both).2
    have back : DefinedTransfer n w a' r' := by
      constructor
      · exact ((f i).map_rel (transferSymbol n) (transferPack n w a' r')).mp
          ((MapClause.realize_atom n (f i) w a' r').mpr d.1)
      · exact fun eq => d.2 (congrArg (fun c => f i ∘ c) eq)
    have off : w ≠ path i := fun eq => ne ((congrArg (f i) eq).trans (hp i).symm)
    rw [Set.range_comp,Set.image_subset_iff,← ho i] at orig
    rw [Set.range_comp,req_eq]
    exact Set.image_mono ((b i).off_path w off a' r' back orig)

end VCSimpler.FO.Auxiliary.FaceWeight
