module

import Mathlib.Data.Fintype.Perm
public import VCSimpler.FO.UnsignedCovers

/-! # Recover the limiting entries without fixing a root enumeration

Each finite cover can induce a different bijection of the two roots.
Directedness picks one that respects the inequality at the supremum.
Comparison in both directions then gives equality, also at infinite
entries. The admissible bijections can encode any earlier labels.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.Round

open Finset
open scoped Classical ENat

variable {X Y I J : Type} [DecidableEq X] [DecidableEq Y] [Preorder I] [Preorder J]
  {s : Round X I} {t : Round Y J} {i : I} {j : J}

/-- For each source enlargement some possibly larger source cover has
its entries on the root copied under an allowed root correspondence. -/
def CopiesRows (s : Round X I) (t : Round Y J) (i : I) (j : J)
    (allowed : (↥(s.points i) ≃ ↥(t.points j)) → Prop) : Prop :=
  ∀ a ≥ i, ∃ b ≥ a, ∃ c ≥ j, ∃ f, allowed f ∧
    ∀ x : s.points i, s.entry (s.points b) x = t.entry (t.points c) (f x)

variable {allowed : (↥(s.points i) ≃ ↥(t.points j)) → Prop}

theorem CopiesRows.le [IsDirectedOrder I] (h : CopiesRows s t i j allowed) :
    ∃ f, allowed f ∧ ∀ x : s.points i, s.b x ≤ t.b (f x) := by
  by_contra! no
  have fail (f : {f // allowed f}) :
      ∃ a : I, ∃ x : s.points i, t.b (f.val x) < s.entry (s.points a) x := by
    obtain ⟨x,lt⟩ := no f.val f.property
    obtain ⟨a,lt'⟩ := lt_iSup_iff.mp lt
    exact ⟨a,x,lt'⟩
  choose a bad using fail
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨d,bound⟩ := (Set.finite_range a).bddAbove
  obtain ⟨e,ie,de⟩ := exists_ge_ge i d
  obtain ⟨b,eb,c,_,f,ok,row⟩ := h e ie
  obtain ⟨x,lt⟩ := bad ⟨f,ok⟩
  have le := s.row_mono ((bound (Set.mem_range_self (f := a) ⟨f,ok⟩)).trans (de.trans eb)) x
  exact lt.not_ge (le.trans ((row x).trans_le (le_iSup (fun k => t.entry (t.points k) (f x)) c)))

/-- A permutation of a finite set cannot increase one value without
decreasing another. Restrict to the points strictly above that value. -/
private theorem perm_eq {A : Type} [Finite A] (v : A → ℕ∞) (p : A ≃ A)
    (inc : ∀ x, v x ≤ v (p x)) (x : A) : v (p x) = v x := by
  by_contra ne
  let U := {y // v x < v y}
  let q : U → U := fun y => ⟨p y.val,y.property.trans_le (inc y.val)⟩
  have inj : Function.Injective q :=
    fun _ _ eq => Subtype.ext (p.injective (congrArg Subtype.val eq))
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨p x,(inc x).lt_of_ne (Ne.symm ne)⟩
  exact y.property.ne (congrArg v (p.injective (congrArg Subtype.val e))).symm

/-- The two directions may use different matches. Some allowed match
preserves all the limiting entries simultaneously. -/
theorem CopiesRows.eq [IsDirectedOrder I] [IsDirectedOrder J]
    (forth : CopiesRows s t i j allowed)
    (back : CopiesRows t s j i fun g => allowed g.symm) :
    ∃ f, allowed f ∧ ∀ x : s.points i, s.b x = t.b (f x) := by
  obtain ⟨f,ok,le⟩ := forth.le
  obtain ⟨g,_,ge⟩ := back.le
  refine ⟨f,ok,fun x => le_antisymm (le x) ?_⟩
  exact (ge (f x)).trans_eq (perm_eq (fun y => s.b y.val) (f.trans g)
    (fun y => (le y).trans (ge (f y))) x)

end VCSimpler.FO.Unsigned.Round
