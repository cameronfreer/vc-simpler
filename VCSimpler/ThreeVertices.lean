module

public import VCSimpler.PairCut
public import Mathlib.Data.Fintype.Pi

/-! # A reversal on three vertices

The displayed positions on a,b,c have the order
a < b < c < bc < ab < ac. At first the ray begins between ab and ac.
After c is demoted, ab can be put in the ray. -/

@[expose] public section

namespace VCSimpler.PairCut.Three

open Set

abbrev V := Fin 3

def pos (i j : V) : ℕ :=
  if i = j then i.val else if i.val + j.val = 2 then 5 else if i.val + j.val = 1 then 4 else 3

def table : Table V :=
  ⟨fun i j => if j < i then 1 else 0, fun i j k l => pos i j < pos k l, fun _ _ _ => False⟩

def keep : Set V := {i | i < 2}

theorem legal : Legal table univ pos := by
  refine ⟨?_,fun _ _ => ?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [table]
  · exact id
  · intro i _ j
    simp [table,pos]
  · intro i _ j _
    unfold pos
    by_cases e : i = j
    · subst j
      rfl
    simp only [e,Ne.symm e,ite_false,Nat.add_comm i.val j.val]
  · have check : ∀ i j k : V, pos i i = pos j k → i = j ∧ i = k := by decide
    exact fun i _ j _ k _ => check i j k
  · exact fun _ _ _ _ _ _ _ _ => Iff.rfl
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl

theorem keep_legal : Legal table keep pos := by
  apply legal.retag (subset_univ _)
  intro i hi j _ lt
  simp only [pos,ite_true] at lt
  exact lt_trans (show j < i from lt) hi

/-- On the finite support the ray status of an edge requires genuine
endpoints and its position to lie beyond the designated boundary. -/
def ray (Q : Set V) (bound : ℕ) (i j : V) :=
  i ∈ Q ∧ j ∈ Q ∧ i ≠ j ∧ bound < pos i j

theorem reversal :
    ¬ray univ 4 0 1 ∧ ray univ 4 0 2 ∧ ray keep 1 0 1 ∧ ¬ray keep 1 0 2 ∧
    (∀ e, allows table univ e → requested table keep e) ∧
    ¬(∀ e, allows table keep e → requested table univ e) := by
  refine ⟨?_,?_,?_,?_,(list_inclusion_iff legal keep_legal).mpr (subset_univ _),?_⟩
  · simp [ray,pos]
  · simp [ray,pos]
  · simp [ray,pos,keep]
  · simp [ray,pos,keep]
  · intro h
    have bad : (2 : V) ∈ keep := (list_inclusion_iff keep_legal legal).mp h (mem_univ _)
    exact lt_irrefl (2 : V) bad

end VCSimpler.PairCut.Three
