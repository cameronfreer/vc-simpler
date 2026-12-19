module

public import VCSimpler.FO.FaceStepBirth

/-! # Transport of path tags along arbitrary auxiliary embeddings -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language Restriction

variable {A M : Type} [lang.Structure A] [lang.Structure M] {n : ℕ} [NeZero n]
  {path : A} {original : Set A} {J : Type}

/-- On inputs from the original set, the embedded path still carries the
same tags. The common output set is the image of the old finite set. -/
theorem Tags.extend (tags : Tags n path original J) (f : A ↪[lang] M)
    (old : FiniteLaws (n+1) A MapBlockLaws) (o : OrderLaws M) (maps : MapLaws n M) :
    Nonempty (Tags n (f path) (f '' original) J) := by
  have left : (diagram (n+1) (id : A → A)).Matches f :=
    ⟨f.injective,fun s a => f.map_rel s.val.2 a⟩
  refine ⟨⟨f ∘ tags.src,f ∘ tags.dst,f.injective.comp tags.inj,
    f '' tags.common,tags.finite.image f,?_⟩⟩
  intro a r d sub
  obtain ⟨b,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp
    (sub.trans (Set.image_subset_range f original))
  obtain ⟨c,prev,rfl⟩ := defined_of_match old left o maps path b d
  rw [Set.range_comp] at sub
  have orig := (Set.image_subset_image_iff f.injective).mp sub
  rintro _ ⟨j,rfl⟩
  rcases tags.carries b c prev orig _ (Set.mem_range_self j) with h | ⟨i,⟨k,hk⟩,hi⟩
  · exact .inl (Set.mem_image_of_mem f h)
  · exact .inr ⟨i,⟨k,congrArg f hk⟩,congrArg f hi⟩

/-- For tags on the whole seed, the original set in the extension is its range. -/
theorem Tags.extend_univ (tags : Tags n path Set.univ J) (f : A ↪[lang] M)
    (old : FiniteLaws (n+1) A MapBlockLaws) (o : OrderLaws M) (maps : MapLaws n M) :
    Nonempty (Tags n (f path) (Set.range f) J) := by
  simpa only [Set.image_univ] using tags.extend f old o maps

end VCSimpler.FO.Auxiliary.FaceWeight
