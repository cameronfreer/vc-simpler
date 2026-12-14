module

public import VCSimpler.FO.AuxiliaryStableBlock
public import VCSimpler.FO.UnsignedSystems

/-! # Stable families as finite sets of surviving points

Equality of two representatives is eventual equality. Once a block is
stable, this relation on its edges is equality already at its first
stable level. -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset
open UnsignedCode

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {l : Laws M} {p : ℕ → M}

def point (l : Laws M) (r : Run p) : Point l p := Quotient.mk _ r

theorem point_eq_iff (l : Laws M) (r s : Run p) :
    point l r = point l s ↔ ∃ i, ∀ j ≥ i, r.edge j = s.edge j := by
  refine ⟨fun eq => Run.permanent l (Quotient.exact eq),?_⟩
  rintro ⟨i,h⟩
  exact Quotient.sound (show r.meet s from ⟨i,h i le_rfl⟩)

structure Tail (l : Laws M) (p : ℕ → M) where
  W : ℕ → Finset M
  k : ℕ
  stable : ∀ i ≥ k, Stable l (i+1) (p (i+1)) (W i) (W (i+1))

namespace Tail

variable (t : Tail l p) {i j : ℕ}

abbrev E (i : ℕ) := Stable.E l (i+1) (t.W i)

abbrev Has (i : ℕ) (A : Finset M) := A ∈ edgesOn l.toLocalLaws (i+1) (t.W i)

theorem next {A : Finset M} (hi : t.k ≤ i) (ha : t.Has i A) :
    ∃ B, t.Has (i+1) B ∧ Moves (i+1) (p (i+1)) A B :=
  ⟨_,((t.stable i hi).e ⟨A,ha⟩).property,(t.stable i hi).entry ⟨A,ha⟩⟩

theorem carries (hi : t.k ≤ i) {r : Run p} (hr : t.Has i (r.edge i)) (le : i ≤ j) :
    t.Has j (r.edge j) := by
  induction j,le using Nat.le_induction with
  | base => exact hr
  | succ j le ih =>
    obtain ⟨B,mem,m⟩ := t.next (hi.trans le) ih
    exact Moves.unique l m (r.follows j (Nat.zero_le _)) ▸ mem

theorem reflects (hi : t.k ≤ i) {r s : Run p} (hr : t.Has i (r.edge i))
    (hs : t.Has i (s.edge i)) (eq : r.edge (i+1) = s.edge (i+1)) :
    r.edge i = s.edge i := by
  let a : t.E i := ⟨r.edge i,hr⟩
  let b : t.E i := ⟨s.edge i,hs⟩
  let c : t.E (i+1) := ⟨r.edge (i+1),t.carries hi hr (Nat.le_succ _)⟩
  have e := (t.stable i hi).moves
  exact congrArg Subtype.val ((t.stable i hi).e.injective
    (((e a c).mp (r.follows i (Nat.zero_le _))).trans
      ((e b c).mp (show Moves (i+1) (p (i+1)) (s.edge i) (r.edge (i+1)) from
        eq.symm ▸ s.follows i (Nat.zero_le _))).symm))

theorem equal_at (hi : t.k ≤ i) {r s : Run p} (hr : t.Has i (r.edge i))
    (hs : t.Has i (s.edge i)) : point l r = point l s ↔ r.edge i = s.edge i := by
  refine ⟨fun eq => ?_,fun e => Quotient.sound (show r.meet s from ⟨i,e⟩)⟩
  obtain ⟨j,h⟩ := (point_eq_iff l r s).mp eq
  suffices ∀ a ≥ i, r.edge a = s.edge a → r.edge i = s.edge i from
    this (max i j) (le_max_left _ _) (h _ (le_max_right _ _))
  intro a le
  induction a, le using Nat.le_induction with
  | base => exact id
  | succ a le ih => exact fun e => ih (t.reflects (hi.trans le)
      (t.carries hi hr le) (t.carries hi hs le) e)

theorem exists_run (onto : Onto l) (path : MarkedPath p) (hi : t.k ≤ i)
    (A : t.E i) : ∃ r : Run p, r.edge i = A.val := by
  classical
  let step (j : ℕ) (B : Finset M) :=
    if h : t.k ≤ j ∧ t.Has j B then (t.next h.1 h.2).choose else ∅
  let a : ℕ → Finset M := Nat.rec A.val (fun j B => if i ≤ j then step j B else A.val)
  have begin_eq : a i = A.val := by
    cases i with
    | zero => rfl
    | succ i => exact ite_eq_right (Nat.not_succ_le_self i)
  have adv (j) (le : i ≤ j) (mem : t.Has j (a j)) :
      t.Has (j+1) (a (j+1)) ∧ Moves (j+1) (p (j+1)) (a j) (a (j+1)) := by
    have eq : a (j+1) = step j (a j) := ite_eq_left le
    have h : t.k ≤ j ∧ t.Has j (a j) := ⟨hi.trans le,mem⟩
    rw [eq, show step j (a j) = (t.next h.1 h.2).choose from dite_eq_left h]
    exact (t.next h.1 h.2).choose_spec
  have valid (j : ℕ) (le : i ≤ j) : t.Has j (a j) := by
    induction j, le using Nat.le_induction with
    | base => rw [begin_eq]; exact A.property
    | succ j le ih => exact (adv j le ih).1
  have follows : Follows p a i := fun j le => (adv j le (valid j le)).2
  obtain ⟨b,hb,e⟩ := follows.from_one l onto path
  exact ⟨⟨b,hb⟩,(e i le_rfl).trans begin_eq⟩

noncomputable def decode (i : ℕ) (hi : t.k ≤ i) :
    DecodedBlock l.toLocalLaws (i+1) (t.W i) :=
  (DecodedBlock.exists_of_light _ _ (t.stable i hi).vert (t.stable i hi).light).some

end Tail
end VCSimpler.FO.Auxiliary.Survival
