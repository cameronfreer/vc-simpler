module

public import Mathlib.Data.Set.Finite.Range

/-! # Tracing a missing extension through marked diagrams

A table records joint occurrences of a marked diagram and the extension
list at specified coordinates. The marks can include several earlier
parameters. A refinement keeps those coordinates and may add witnesses.
No isolation assumption is made on the lists in either table.
-/

@[expose] public section

namespace VCSimpler.ListDescent

open Set

variable {D L : Type*}

abbrev Table (D L : Type*) := D → Set L → Prop

def diagrams (T : Table D L) : Set D := {d | ∃ r, T d r}
def lists (T : Table D L) : Set (Set L) := {r | ∃ d, T d r}

/-- An attainable bound and the ability to include any finite set of
positive demands in its diagram. The target table need not attain bounds. -/
structure Comparison (A B : Table D L) (refines : D → D → Prop) : Prop where
  bound : ∀ r ∈ lists B, ∃ d, B d r ∧
    ∀ e, refines e d → ∀ t, A e t → t ⊆ r
  extend : ∀ d r, B d r → ∀ F : Set L, F.Finite → F ⊆ r →
    ∃ e, refines e d ∧ B e r ∧ ∀ t, A e t → F ⊆ t

/-- Approximation by strictly smaller lists, with the same root. -/
def Approximated (S : Set (Set L)) (r : Set L) : Prop :=
  ∀ F : Set L, F.Finite → F ⊆ r → ∃ t ∈ S, t ⊂ r ∧ F ⊆ t

theorem infinitely_many {S : Set (Set L)} {r : Set L} (h : Approximated S r) :
    {t ∈ S | t ⊂ r}.Infinite := by
  intro fin
  let T := {t ∈ S | t ⊂ r}
  have miss (t : T) : ∃ x ∈ r, x ∉ t.val := exists_of_ssubset t.property.2
  choose x inside outside using miss
  have : Finite T := fin
  obtain ⟨s, hs, lt, incl⟩ := h (range x) (finite_range x) (range_subset_iff.mpr inside)
  let t : T := ⟨s, hs, lt⟩
  exact outside t (incl (mem_range_self t))

variable {A B : Table D L} {refines : D → D → Prop}

/-- If there is no lower diagram separating the tables, arbitrary finite
parts of every missing list can be realized on strict sublists. -/
theorem descend (cmp : Comparison A B refines) {r : Set L}
    (real : r ∈ lists B) (miss : r ∉ lists A) :
    Approximated (lists A) r ∨ ∃ d ∈ diagrams B, d ∉ diagrams A := by
  by_cases sep : ∃ d ∈ diagrams B, d ∉ diagrams A
  · exact .inr sep
  left
  obtain ⟨d, hd, cap⟩ := cmp.bound r real
  intro F fin sub
  obtain ⟨e, he, eb, pos⟩ := cmp.extend d r hd F fin sub
  have present : e ∈ diagrams A := by
    by_contra h
    exact sep ⟨e, ⟨r, eb⟩, h⟩
  obtain ⟨t, ht⟩ := present
  have smaller : t ⊂ r := ⟨cap e he t ht, fun rev =>
    miss ⟨e, (Set.Subset.antisymm (cap e he t ht) rev) ▸ ht⟩⟩
  exact ⟨t, ⟨e, ht⟩, smaller, pos t ht⟩

/-- No uniform bound on refinements and no linear order is required.
The interface may forget auxiliary positions when linking the two tables. -/
theorem two_steps {E K : Type*} {S T : Table E K} {below : E → E → Prop}
    (upper : Comparison A B refines) (lower : Comparison S T below)
    (tag : D → Set K)
    (view : ∀ d ∈ diagrams B, tag d ∈ lists T)
    (read : ∀ d ∈ diagrams B, tag d ∈ lists S → d ∈ diagrams A)
    {r : Set L} (real : r ∈ lists B) (miss : r ∉ lists A) :
    Approximated (lists A) r ∨
    (∃ s ∈ lists T, s ∉ lists S ∧ Approximated (lists S) s) ∨
    ∃ e ∈ diagrams T, e ∉ diagrams S := by
  rcases descend upper real miss with h | ⟨d, hd, lost⟩
  · exact .inl h
  let s := tag d
  have hs : s ∈ lists T := view d hd
  have notin : s ∉ lists S := fun e => lost (read d hd e)
  rcases descend lower hs notin with h | h
  · exact .inr (.inl ⟨s, hs, notin, h⟩)
  · exact .inr (.inr h)

end VCSimpler.ListDescent
