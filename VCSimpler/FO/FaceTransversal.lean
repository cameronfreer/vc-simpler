module

public import VCSimpler.FO.FacePrefix

/-! # Extending a light family to a transversal

A transversal contains exactly one generator from each occupied prefix.
A finite set of generators with light pairs extends to one at the current
level. The entire transversal can then be kept at any later level.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool.Prefix

open Finset
open scoped Classical

variable {X : Type} {F : Finset X} {n m : ℕ}
    (cost : ℕ → ℕ) (e : X ↪ (ℕ → Fin 2))

def Light (n : ℕ) (F : Finset X) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, weight cost e n x y = 0

def Transversal (n : ℕ) (F : Finset X) : Prop :=
  Light cost e n F ∧ ∀ x : X, ∃ y ∈ F, code cost e n y = code cost e n x

theorem light_iff_injOn :
    Light cost e n F ↔ Set.InjOn (code cost e n) (↑F) := by
  constructor
  · intro h x hx y hy eq
    exact ((light_iff cost e n).mp (h x hx y hy)).resolve_right (fun ne => ne eq)
  intro h x hx y hy
  exact (light_iff cost e n).mpr (or_iff_not_imp_left.mpr fun ne eq => ne (h hx hy eq))

variable {cost e}

/-- Choose a representative already in F if one exists. -/
theorem Light.extend (h : Light cost e n F) :
    ∃ G : Finset X, F ⊆ G ∧ Transversal cost e n G := by
  let f := code cost e n
  let R := Set.range f
  have sel (i : R) : ∃ x, f x = i.val ∧ ((∃ z ∈ F, f z = i.val) → x ∈ F) := by
    by_cases p : ∃ z ∈ F, f z = i.val
    · obtain ⟨z,hz,q⟩ := p
      exact ⟨z,q,fun _ => hz⟩
    obtain ⟨z,q⟩ := i.property
    exact ⟨z,q,fun a => (p a).elim⟩
  choose r eq old using sel
  let G := univ.image r
  have mem (i : R) : r i ∈ G := mem_image_of_mem _ (mem_univ _)
  refine ⟨G,?_,(light_iff_injOn cost e).mpr ?_,?_⟩
  · intro x hx
    let i : R := ⟨f x,x,rfl⟩
    have same : r i = x := (light_iff_injOn cost e).mp h (old i ⟨x,hx,rfl⟩) hx (eq i)
    exact same ▸ mem i
  · intro x hx y hy same
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ G from hx)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show y ∈ G from hy)
    exact congrArg r (Subtype.ext ((eq i).symm.trans (same.trans (eq j))))
  · intro x
    let i : R := ⟨f x,x,rfl⟩
    exact ⟨r i,mem i,eq i⟩

theorem Light.later (h : Light cost e n F) (le : n ≤ m) :
    Light cost e m F := by
  intro x hx y hy
  exact Nat.eq_zero_of_le_zero ((weight_anti cost e x y le).trans_eq (h x hx y hy))

theorem Transversal.extend (h : Transversal cost e n F) (le : n ≤ m) :
    ∃ G : Finset X, F ⊆ G ∧ Transversal cost e m G :=
  (h.1.later le).extend

theorem eventually_transversal (cost : ℕ → ℕ) (e : X ↪ (ℕ → Fin 2)) (F : Finset X) :
    ∃ N, ∀ n ≥ N, cost (depth cost n) ≤ n ∧
      ∃ G : Finset X, F ⊆ G ∧ Transversal cost e n G := by
  obtain ⟨N,h⟩ := eventually_injective cost e F
  exact ⟨N,fun n le => ⟨(h n le).1, ((light_iff_injOn cost e).mpr (h n le).2).extend⟩⟩

end VCSimpler.FO.FacePool.Prefix
