module

public import VCSimpler.ListDescent

/-! # The existential-universal comparison of pointed lists

An outer existential tuple selects a list r. All finite extensions
must have their labels in a prescribed set. We can test every upper
bound directly, without manipulating an infinitary syntax tree.
-/

@[expose] public section

namespace VCSimpler.ListDescent

open Set

variable {L : Type*}

def theory (A : Set (Set L)) : Set (Set L) := {D | ∃ r ∈ A, r ⊆ D}

theorem theory_le {A B : Set (Set L)} :
    theory A ⊆ theory B ↔ ∀ r ∈ A, ∃ s ∈ B, s ⊆ r := by
  constructor
  · exact fun h r hr => h ⟨r,hr,Subset.rfl⟩
  · rintro h _ ⟨r,hr,e⟩
    obtain ⟨s,hs,u⟩ := h _ hr
    exact ⟨s,hs,u.trans e⟩

variable {G A P : Set (Set (Set L))}

/-- The approximation obstruction lives over the very tuple witnessing
a failed inclusion. It uses one list s on the pointed side. -/
theorem upper_or_approx
    (copy : ∀ r ∈ A, ∃ s ∈ P, ∀ d ∈ s, ∀ F : Set L, F.Finite → F ⊆ d →
      ∃ t ∈ r, F ⊆ t ∧ t ⊆ d)
    {D : Set (Set L)} (yes : D ∈ theory A) (no : D ∉ theory P) :
    ∃ r ∈ A, r ⊆ D ∧ ∃ s ∈ P, ∃ d ∈ s, d ∉ D ∧ Approximated r d := by
  obtain ⟨r,hr,sub⟩ := yes
  obtain ⟨s,hs,h⟩ := copy r hr
  have miss : ¬ s ⊆ D := fun e => no ⟨s,hs,e⟩
  obtain ⟨d,hd,out⟩ := Set.not_subset.mp miss
  refine ⟨r,hr,sub,s,hs,d,hd,out,?_⟩
  intro F fin le
  obtain ⟨t,ht,lo,hi⟩ := h d hd F fin le
  exact ⟨t,ht,⟨hi,fun rev => out ((Subset.antisymm hi rev) ▸ sub ht)⟩,lo⟩

theorem sandwich (align : ∀ s ∈ G, ∃ r ∈ A, r ⊆ s)
    (copy : ∀ r ∈ A, ∃ s ∈ P, ∀ d ∈ s, ∀ F : Set L, F.Finite → F ⊆ d →
      ∃ t ∈ r, F ⊆ t ∧ t ⊆ d)
    (isol : ∀ s ∈ P, ∀ d ∈ s, ∀ r ∈ A, ¬Approximated r d) :
    theory G ⊆ theory A ∧ theory A ⊆ theory P := by
  refine ⟨theory_le.mpr align,?_⟩
  intro D yes
  by_contra no
  obtain ⟨r,hr,_,s,hs,d,hd,_,bad⟩ := upper_or_approx copy yes no
  exact isol s hs d hd r hr bad

end VCSimpler.ListDescent
