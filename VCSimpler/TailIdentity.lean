module

public import VCSimpler.UncountableTower

/-! # Permutations of the countable ordinals that preserve order on a tail -/

@[expose] public section

namespace VCSimpler.UncountableModel.Tower

open Set

theorem countable_Iio_index (i : Index) : (Iio i).Countable :=
  (Cardinal.countable_Iio_of_lt_omega_one i.property).preimage Subtype.val_injective

theorem bounded_countable (s : Set Index) (h : s.Countable) :
    ∃ a : Index, ∀ i ∈ s, i < a := by
  obtain ⟨a, ha, bound⟩ := h.exists_lt_omega_one_forall_lt (r := Subtype.val)
    (fun i _ => i.property)
  exact ⟨⟨a, ha⟩, bound⟩

/-- A downward move forces the orbit to keep descending until it leaves the tail. -/
private theorem countable_moved_down (f : Index ≃ Index)
    (h : ∃ a : Index, StrictMonoOn f (Ici a)) : {i | f i < i}.Countable := by
  obtain ⟨a, ha⟩ := h
  have hits (i : Index) (hi : f i < i) : ∃ n : ℕ, f^[n] i < a := by
    induction i using (wellFounded_lt (α := Index)).induction with
    | h i ih =>
      by_cases le : a ≤ f i
      · obtain ⟨n, hn⟩ := ih (f i) hi (ha le (le.trans hi.le) hi)
        exact ⟨n + 1, hn⟩
      · exact ⟨1, lt_of_not_ge le⟩
  apply (countable_iUnion fun n : ℕ =>
    (countable_Iio_index a).preimage (f.injective.iterate n)).mono
  exact fun i hi => mem_iUnion.mpr (hits i hi)

theorem eventually_identity (f : Index ≃ Index)
    (h : ∃ a : Index, StrictMonoOn f (Ici a))
    (g : ∃ b : Index, StrictMonoOn f.symm (Ici b)) :
    ∃ c : Index, ∀ i, c ≤ i → f i = i := by
  obtain ⟨c, hc⟩ := bounded_countable _ ((countable_moved_down f h).union
    ((countable_moved_down f.symm g).preimage f.injective))
  refine ⟨c, fun i hi => ?_⟩
  by_contra ne
  apply (hc i ?_).not_ge hi
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact Or.inl lt
  · right
    change f.symm (f i) < f i
    rwa [f.symm_apply_apply]

end VCSimpler.UncountableModel.Tower
