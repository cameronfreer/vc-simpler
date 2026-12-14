module

public import VCSimpler.FO.TriangleExtension
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card

/-! # Bounding the tests in a one-triangle extension -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

variable {V : Type*} {G : SimpleGraph V} {D A B : Set V} {o : V}
  {k n : ℕ} {i : Fin k} {c : Fin k → V}

/-- The proposed center supplies the only owner missing from the old diagram. -/
theorem NewTest.owners (h : NewTest G D A B o (k := k) i c) (ho : Owner G o) :
    ∀ j, Owner G (c j) := by
  obtain ⟨_, ci, _, _, old, _⟩ := h
  intro j
  by_cases e : j = i
  · rwa [e, ci]
  · exact (old j e).2.2.1

/-- Each center is either the proposed center or the unique owner of a listed
tip. The list may repeat tips and may include vertices outside the test. -/
theorem NewTest.bound (h : NewTest G D A B o (k := k) i c) (L : Laws G)
    (d : Fin n → V) (hd : D = Set.range d) : k ≤ n + 1 := by
  classical
  obtain ⟨inj, ci, a, b, old, _⟩ := h
  let owner (x : V) := if hx : Tip G x then (tip_owner L hx).exists.choose else o
  let list : Fin (n + 1) → V := Fin.cons o (owner ∘ d)
  have covered (j : Fin k) : ∃ l, list l = c j := by
    by_cases e : j = i
    · exact ⟨0, by simp [list, e, ci]⟩
    obtain ⟨mem, _, ho, tri, _⟩ := old j e
    rw [hd] at mem
    obtain ⟨l, hl⟩ := mem
    have tip : Tip G (a j) := ⟨c j, b j, ho, tri⟩
    refine ⟨l.succ, ?_⟩
    simp only [list, Fin.cons_succ, Function.comp_apply, hl, owner, tip, dite_true]
    exact (tip_owner L tip).unique (tip_owner L tip).exists.choose_spec ⟨ho, tri.1⟩
  choose f hf using covered
  have fi : Function.Injective f := fun j l eq =>
    inj ((hf j).symm.trans ((congrArg list eq).trans (hf l)))
  simpa using Fintype.card_le_of_injective f fi

/-- T3 only consults tests of size at least six on tuples of centers. -/
theorem T3.congr {P Q : (k : ℕ) → (Fin k → V) → Prop} (t : T3 G P)
    (e : ∀ k, 6 ≤ k → ∀ c, (∀ i, Owner G (c i)) → (P k c ↔ Q k c)) : T3 G Q := by
  intro o ho D A B fin closed sa sb ia ib dis foreign ok
  apply t o ho D A B fin closed sa sb ia ib dis foreign
  intro k hk i c new
  exact (e k hk c (new.owners ho)).mpr (ok k hk i c new)

end VCSimpler.FO.TriangleGraph
