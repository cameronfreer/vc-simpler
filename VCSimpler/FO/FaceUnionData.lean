module

public import VCSimpler.FO.UnsignedUnion

/-! # Merging the data on a finite family of faces

On every mask contained in a face the overlap condition determines both
the grade and the row. Give crossing masks temporary numerical values.
The only part added to the inherited parts is the whole union.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset UnsignedCode

variable {ι : Type*} {X : Type} [DecidableEq X]

/-- Outside all faces there are no prescribed numerical data. -/
private def fallback : Data X where
  part _ := True
  grade B := B.card
  row B x := if x ∈ B then 1 else 0
  empty := card_empty
  bound _ := le_rfl
  positive hx := by simp [hx]
  le hx := by rw [ite_eq_left hx]; exact card_pos.mpr ⟨_, hx⟩
  outside hx := ite_eq_right hx

/-- Paste the data on all faces, including the case of an empty family.
The intersection hypothesis is stated on the first side only, since
agreement transfers it to the second. No assumption on mixed masks is needed. -/
theorem union_data (S : Finset ι) (d : ι → Data X) (C : ι → Finset X)
    (whole : ∀ i ∈ S, (d i).part (C i))
    (closed : ∀ i ∈ S, InterClosed (d i).part)
    (overlap : ∀ i ∈ S, ∀ j ∈ S, (d i).part (C i ∩ C j))
    (same : ∀ i ∈ S, ∀ j ∈ S, Union.SameOn (d i) (d j) (C i ∩ C j)) :
    ∃ p : Data X, InterClosed p.part ∧
      (∀ i ∈ S, Union.SameOn (d i) p (C i)) ∧
      ∀ A, p.part A ↔ (A = S.biUnion C ∨ ∃ i ∈ S, A ⊆ C i ∧ (d i).part A) := by
  classical
  let pick (A : Finset X) : Data X :=
    if h : ∃ j ∈ S, A ⊆ C j then d h.choose else fallback
  have inherited (i) (hi : i ∈ S) (A) (sub : A ⊆ C i) :
      Union.SameOn (d i) (pick A) A := by
    have h : ∃ j ∈ S, A ⊆ C j := ⟨i, hi, sub⟩
    unfold pick
    rw [dite_eq_left h]
    have e := same i hi h.choose h.choose_spec.1
    have le := subset_inter sub h.choose_spec.2
    exact ⟨fun B b => e.part B (b.trans le), fun B b => e.grade B (b.trans le),
      fun B b => e.row B (b.trans le)⟩
  let P (A : Finset X) := A = S.biUnion C ∨ ∃ i ∈ S, A ⊆ C i ∧ (d i).part A
  let p : Data X := {
    part := P
    grade := fun A => (pick A).grade A
    row := fun A => (pick A).row A
    empty := (pick ∅).empty
    bound := fun A => (pick A).bound A
    positive := fun {A _} h => (pick A).positive h
    le := fun {A _} h => (pick A).le h
    outside := fun {A _} h => (pick A).outside h }
  have agree (i) (hi : i ∈ S) : Union.SameOn (d i) p (C i) := by
    refine ⟨?_, fun A sub => (inherited i hi A sub).grade A (Subset.refl A),
      fun A sub => (inherited i hi A sub).row A (Subset.refl A)⟩
    intro A sub
    refine ⟨fun ha => Or.inr ⟨i, hi, sub, ha⟩, ?_⟩
    rintro (rfl | ⟨j, hj, sj, a⟩)
    · rw [Subset.antisymm sub (subset_biUnion_of_mem C hi)]
      exact whole i hi
    · exact ((same i hi j hj).part A (subset_inter sub sj)).mpr a
  refine ⟨p, ?_, agree, fun _ => Iff.rfl⟩
  have within {A} (a : P A) : A ⊆ S.biUnion C := by
    rcases a with rfl | ⟨i, hi, sub, _⟩
    · exact Subset.refl _
    · exact sub.trans (subset_biUnion_of_mem C hi)
  intro A B ha hb
  change P A at ha
  change P B at hb
  change P (A ∩ B)
  rcases ha with rfl | ⟨i, hi, ai, a⟩
  · rw [inter_eq_right.mpr (within hb)]
    exact hb
  rcases hb with rfl | ⟨j, hj, bj, b⟩
  · rw [inter_eq_left.mpr (ai.trans (subset_biUnion_of_mem C hi))]
    exact Or.inr ⟨i, hi, ai, a⟩
  -- Restrict the second part to the overlap before intersecting on the first side.
  have e := same i hi j hj
  have root := (e.part _ (Subset.refl _)).mp (overlap i hi j hj)
  have trace := (e.part _ inter_subset_right).mpr (closed j hj b root)
  have mixed := closed i hi a trace
  rw [← inter_assoc, inter_eq_left.mpr (subset_inter
    (inter_subset_left.trans ai) (inter_subset_right.trans bj))] at mixed
  exact Or.inr ⟨i, hi, inter_subset_left.trans ai, mixed⟩

/-- The same construction when compatibility is supplied only for distinct faces. -/
theorem union_data_of_pairwise (S : Finset ι) (d : ι → Data X) (C : ι → Finset X)
    (whole : ∀ i ∈ S, (d i).part (C i))
    (closed : ∀ i ∈ S, InterClosed (d i).part)
    (pairs : (S : Set ι).Pairwise fun i j =>
      (d i).part (C i ∩ C j) ∧ Union.SameOn (d i) (d j) (C i ∩ C j)) :
    ∃ p : Data X, InterClosed p.part ∧
      (∀ i ∈ S, Union.SameOn (d i) p (C i)) ∧
      ∀ A, p.part A ↔ (A = S.biUnion C ∨ ∃ i ∈ S, A ⊆ C i ∧ (d i).part A) := by
  refine union_data S d C whole closed ?_ ?_
  · intro i hi j hj
    rcases eq_or_ne i j with rfl | ne
    · rw [inter_self]
      exact whole i hi
    · exact (pairs hi hj ne).1
  · intro i hi j hj
    rcases eq_or_ne i j with rfl | ne
    · exact ⟨fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    · exact (pairs hi hj ne).2

end VCSimpler.FO.Unsigned.FaceBoundary
