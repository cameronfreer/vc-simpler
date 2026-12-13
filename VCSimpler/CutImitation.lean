module

public import Mathlib.Data.Set.Finite.Basic

/-! # Imitating an exceptional tuple outside its list

Here D indexes positive tests over fixed parameters, L indexes the demands
of a single tuple and K indexes strict comparison witnesses. The parameters
are fixed on both sides. No linear order or discreteness of all lists is
needed for the imitation argument.
-/

@[expose] public section

namespace VCSimpler.Cuts

open Set

variable {X Y D L K : Type*}

structure Diagram (X D L K : Type*) where
  test : X → Set D
  list : X → Set L
  arrow : X → X → Set K

/-- Marks in the pointed generic. An arrow goes from a higher tuple to a
lower one. Its target cannot be a base if its source has the required list. -/
structure Pointed (P : Diagram Y D L K) (q : Set L) where
  base : Y
  blocked : ∀ y, P.list y = q → ∀ k, k ∉ P.arrow y base

/-- Over the parameters an orbit witness fixes the distinguished base
when the joint diagram is copied to P. In the reverse direction we can
forget that base and copy a test and one more demand together. -/
structure Anchor (A : Diagram X D L K) (P : Diagram Y D L K) (q : Set L)
    (p : Pointed P q) where
  root : X
  real : A.list root = q
  toPointed : ∀ y d, d ∈ A.test y → ∀ k ∈ A.arrow y root,
    ∀ F : Set L, F.Finite → F ⊆ A.list y →
      ∃ z, d ∈ P.test z ∧ k ∈ P.arrow z p.base ∧ F ⊆ P.list z
  fromPointed : ∀ z d, d ∈ P.test z → ∀ l ∈ P.list z,
    ∃ x, d ∈ A.test x ∧ l ∈ A.list x

variable {A : Diagram X D L K} {P : Diagram Y D L K} {q : Set L} {p : Pointed P q}

/-- A single root works for every test. The imitating tuple has a
positive demand outside q, so even the failure to be q has a witness. -/
theorem imitate (a : Anchor A P q p) (F : Set L) (finite : F.Finite) (sub : F ⊆ q)
    (isolates : ∀ z, F ⊆ P.list z → P.list z ⊆ q → P.list z = q)
    {y : X} (hy : A.list y = q) (up : (A.arrow y a.root).Nonempty) {d : D}
    (test : d ∈ A.test y) :
    ∃ x, d ∈ A.test x ∧ ∃ l ∈ A.list x, l ∉ q := by
  obtain ⟨k,hk⟩ := up
  obtain ⟨z,hz,edge,pos⟩ := a.toPointed y d test k hk F finite (hy.symm ▸ sub)
  have outside : ¬ P.list z ⊆ q := fun h => p.blocked z (isolates z pos h) k edge
  obtain ⟨l,hl,no⟩ := Set.not_subset.mp outside
  obtain ⟨x,hx,hit⟩ := a.fromPointed z d hz l hl
  exact ⟨x,hx,l,hit,no⟩

/-- A test meeting every upper cone meets the complement, even if the
test is an arbitrary union of positive diagrams over the parameters. -/
theorem no_cofinal_test (a : Anchor A P q p) (F : Set L) (finite : F.Finite)
    (sub : F ⊆ q) (isolates : ∀ z, F ⊆ P.list z → P.list z ⊆ q → P.list z = q)
    (tests : Set D)
    (cofinal : ∀ x, A.list x = q → ∃ y, A.list y = q ∧ (A.arrow y x).Nonempty ∧
      ∃ d ∈ tests, d ∈ A.test y) :
    ∃ x, A.list x ≠ q ∧ ∃ d ∈ tests, d ∈ A.test x := by
  obtain ⟨y,hy,up,d,mem,hit⟩ := cofinal a.root a.real
  obtain ⟨x,hx,l,hl,no⟩ := imitate a F finite sub isolates hy up hit
  exact ⟨x, fun e => no (e ▸ hl), d, mem, hx⟩

/-- A cut need only separate the two sides. Elements within a side
need not be comparable. The two tests record an external demand and
absence of an old witness above a point, respectively. -/
structure Cut (X L : Type*) (q : Set L) where
  list : X → Set L
  le : X → X → Prop
  cross : ∀ x y, list x ≠ q → list y = q → le x y
  old : X → Prop

def Cut.clear (C : Cut X L q) (x : X) := ∀ z, C.le x z → ¬ C.old z

/-- Read whether an old test meets the upper part using only the
extension list one level lower than an unrestricted search would take. -/
theorem cut_test (C : Cut X L q)
    (imit : ∃ y, C.list y = q ∧ (C.clear y → ∃ x, C.clear x ∧ ∃ l ∈ C.list x, l ∉ q))
    (upper : ∀ y z, C.list y = q → C.le y z → C.list z = q) :
    (∃ z, C.list z = q ∧ C.old z) ↔
    ¬ ∃ x, C.clear x ∧ ∃ l ∈ C.list x, l ∉ q := by
  constructor
  · rintro ⟨z,hz,hit⟩ ⟨x,hx,l,hl,no⟩
    exact hx z (C.cross x z (fun e => no (e ▸ hl)) hz) hit
  · intro h
    by_contra absent
    obtain ⟨y,hy,copy⟩ := imit
    exact h (copy fun z le hit => absent ⟨z,upper y z hy le,hit⟩)

end VCSimpler.Cuts
