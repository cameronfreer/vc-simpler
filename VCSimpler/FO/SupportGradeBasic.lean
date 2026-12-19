module

public import VCSimpler.FO.UnsignedUnion
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Finite diagrams of unsigned pieces

An index has a finite ideal of strict predecessors. Each point is fresh in
one cell and may recur only above it. The inherited table is read only on
subsets of individual cells. In particular its arbitrary values on mixed
masks do not enter the calculation.

The grade is calculated recursively over predecessor ideals.
We use finite ideals even if the surrounding types are infinite.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportGrade
open Finset UnsignedCode

/-- A finite-predecessor diagram in common point coordinates. The overlap
condition says that a point shared with a non-successor is old. -/
structure Diagram (ι X : Type) [DecidableEq ι] [DecidableEq X] where
  pred : ι → Finset ι
  irrefl : ∀ i, i ∉ pred i
  trans : ∀ {i j}, i ∈ pred j → pred i ⊆ pred j
  cell : ι → Finset X
  overlap : ∀ {i j}, i ≠ j → j ∉ pred i → cell i ∩ cell j ⊆ (pred j).biUnion cell
  data : Data X

namespace Diagram

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  (D : Diagram ι X) {I P Q : Finset ι} {i j : ι} {B W : Finset X}

/-- We keep the ideals used in the calculation separate from retained parts. -/
def Ideal (I : Finset ι) : Prop := ∀ ⦃i⦄, i ∈ I → D.pred i ⊆ I

def carrier (I : Finset ι) : Finset X := I.biUnion D.cell

def root (j : ι) : Finset X := D.cell j ∩ D.carrier (D.pred j)

def principal (j : ι) : Finset ι := insert j (D.pred j)

theorem ideal_pred (j : ι) : D.Ideal (D.pred j) := fun _ h => D.trans h

theorem ideal_empty : D.Ideal ∅ := fun _ h => (notMem_empty _ h).elim

theorem ideal_insert (hp : D.Ideal P) (sub : D.pred j ⊆ P) :
    D.Ideal (insert j P) := by
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · exact sub.trans (subset_insert _ _)
  · exact (hp hi).trans (subset_insert _ _)

theorem ideal_principal (j : ι) : D.Ideal (D.principal j) :=
  D.ideal_insert (D.ideal_pred j) (Subset.refl _)

theorem principal_sub (hi : D.Ideal I) (hj : j ∈ I) : D.principal j ⊆ I :=
  insert_subset hj (hi hj)

theorem pred_card_lt (hi : D.Ideal I) (hj : j ∈ I) : (D.pred j).card < I.card :=
  card_lt_card ⟨hi hj, fun h => D.irrefl j (h hj)⟩

theorem cell_sub (hj : j ∈ I) : D.cell j ⊆ D.carrier I :=
  fun _ hx => mem_biUnion.mpr ⟨j, hj, hx⟩

theorem carrier_mono (sub : Q ⊆ I) : D.carrier Q ⊆ D.carrier I := by
  intro x hx
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
  exact D.cell_sub (sub hj) h

@[simp] theorem carrier_empty : D.carrier ∅ = ∅ := by simp [carrier]

theorem carrier_insert (j : ι) (P : Finset ι) :
    D.carrier (insert j P) = D.cell j ∪ D.carrier P := by simp [carrier]

theorem root_sub_cell (j : ι) : D.root j ⊆ D.cell j := inter_subset_left

theorem root_sub (hj : D.pred j ⊆ P) : D.root j ⊆ D.carrier P :=
  inter_subset_right.trans (D.carrier_mono hj)

theorem cell_inter_carrier (hp : D.Ideal P) (out : j ∉ P) (sub : D.pred j ⊆ P) :
    D.cell j ∩ D.carrier P = D.root j := by
  refine Subset.antisymm ?_ (subset_inter (D.root_sub_cell j) (D.root_sub sub))
  intro x hx
  obtain ⟨xj,xp⟩ := mem_inter.mp hx
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp xp
  have ne : i ≠ j := by rintro rfl; exact out hi
  exact mem_inter.mpr ⟨xj, D.overlap ne (fun h => out (hp hi h)) (mem_inter.mpr ⟨xi,xj⟩)⟩

theorem inter_carrier_cell (hp : D.Ideal P) (out : j ∉ P) (sub : D.pred j ⊆ P) :
    B ∩ D.carrier P ∩ D.cell j = B ∩ D.root j := by
  rw [inter_assoc, inter_comm (D.carrier P), D.cell_inter_carrier hp out sub]

/-- Induction from an arbitrary subideal to a larger ideal, adding one
maximal cell at a time. The step has access to the unchanged lower ideal. -/
theorem ideal_induction {motive : Finset ι → Prop}
    (hq : D.Ideal Q) (hi : D.Ideal I) (sub : Q ⊆ I) (base : motive Q)
    (step : ∀ P j, D.Ideal P → Q ⊆ P → j ∉ P → D.pred j ⊆ P →
      insert j P ⊆ I → motive P → motive (insert j P)) : motive I := by
  suffices aux : ∀ T : Finset ι, D.Ideal T → Q ⊆ T → T ⊆ I → motive T from
    aux I hi sub (Subset.refl _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht qt ti
    by_cases e : Q = T
    · exact e ▸ base
    obtain ⟨i,hi',ni⟩ := (ssubset_iff_of_subset qt).mp (Finset.ssubset_iff_subset_ne.mpr ⟨qt,e⟩)
    obtain ⟨j,hj,mx⟩ := (T \ Q).exists_max_image (fun k => (D.pred k).card)
      ⟨i, mem_sdiff.mpr ⟨hi',ni⟩⟩
    obtain ⟨jt,nq⟩ := mem_sdiff.mp hj
    have hp : D.Ideal (T.erase j) := by
      intro k hk l hl
      obtain ⟨ne,kt⟩ := mem_erase.mp hk
      refine mem_erase.mpr ⟨?_,ht kt hl⟩
      rintro rfl
      have nk : k ∉ Q := fun h => nq (hq h hl)
      exact (D.pred_card_lt (D.ideal_pred k) hl).not_ge (mx k (mem_sdiff.mpr ⟨kt,nk⟩))
    have qp : Q ⊆ T.erase j := by
      intro k hk
      exact mem_erase.mpr ⟨by rintro rfl; exact nq hk, qt hk⟩
    have pre : D.pred j ⊆ T.erase j := by
      intro k hk
      exact mem_erase.mpr ⟨by rintro rfl; exact D.irrefl _ hk, ht jt hk⟩
    have earlier := ih _ (erase_ssubset jt) hp qp ((erase_subset _ _).trans ti)
    simpa only [insert_erase jt] using
      step _ j hp qp (notMem_erase _ _) pre (by rwa [insert_erase jt]) earlier

def a (B : Finset X) (j : ι) : ℕ := D.data.grade (B ∩ D.root j)

def d (B : Finset X) (j : ι) : ℕ := D.data.grade (B ∩ D.cell j)

def active (I : Finset ι) (B : Finset X) : Finset ι :=
  I.filter fun j => D.a B j < D.d B j

@[simp] theorem mem_active : j ∈ D.active I B ↔ j ∈ I ∧ D.a B j < D.d B j :=
  mem_filter

theorem active_mono (sub : Q ⊆ I) : D.active Q B ⊆ D.active I B := by
  intro j hj
  exact D.mem_active.mpr ⟨sub (D.mem_active.mp hj).1, (D.mem_active.mp hj).2⟩

/-- Recursive form of equation (1). The guard is automatic on ideals. -/
def grade (I : Finset ι) (B : Finset X) : ℕ :=
  (D.active I B).sup fun j =>
    if h : (D.pred j).card < I.card then
      D.d B j + (if grade (D.pred j) B > D.a B j then 1 else 0) +
        (D.active I B \ D.principal j).card
    else 0
termination_by I.card

def term (I : Finset ι) (B : Finset X) (j : ι) : ℕ :=
  D.d B j + (if D.grade (D.pred j) B > D.a B j then 1 else 0) +
    (D.active I B \ D.principal j).card

theorem grade_eq (hi : D.Ideal I) (B : Finset X) :
    D.grade I B = (D.active I B).sup (D.term I B) := by
  rw [grade]
  refine Finset.sup_congr rfl fun j hj => ?_
  rw [dite_eq_left (D.pred_card_lt hi (D.mem_active.mp hj).1)]
  rfl

theorem term_le (hi : D.Ideal I) (hj : j ∈ D.active I B) :
    D.term I B j ≤ D.grade I B := by
  rw [D.grade_eq hi]
  exact Finset.le_sup hj

theorem grade_le_iff (hi : D.Ideal I) {n : ℕ} :
    D.grade I B ≤ n ↔ ∀ j ∈ D.active I B, D.term I B j ≤ n := by
  rw [D.grade_eq hi, Finset.sup_le_iff]

theorem grade_congr (hi : D.Ideal I) (eq : B ∩ D.carrier I = W ∩ D.carrier I) :
    D.grade I B = D.grade I W := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have tr (A : Finset X) (sub : A ⊆ D.carrier I) : B ∩ A = W ∩ A := by
      have h := congrArg (fun U => U ∩ A) eq
      simpa only [inter_assoc, inter_eq_right.mpr sub] using h
    have da (j) (hj : j ∈ I) : D.d B j = D.d W j ∧ D.a B j = D.a W j := by
      unfold d a
      rw [tr _ (D.cell_sub hj), tr _ (D.root_sub (hi hj))]
      exact ⟨rfl,rfl⟩
    have act : D.active I B = D.active I W := by
      ext j
      simp only [mem_active]
      exact and_congr_right fun hj => by rw [(da j hj).1,(da j hj).2]
    rw [D.grade_eq hi,D.grade_eq hi,act]
    refine Finset.sup_congr rfl fun j hj => ?_
    have ji := (D.mem_active.mp hj).1
    have c := ih (D.pred j) ⟨hi ji, fun h => D.irrefl j (h ji)⟩
      (D.ideal_pred j) (tr _ (D.carrier_mono (hi ji)))
    unfold term
    rw [(da j ji).1,(da j ji).2,act,c]

theorem grade_trace (hi : D.Ideal I) (B : Finset X) :
    D.grade I (B ∩ D.carrier I) = D.grade I B :=
  D.grade_congr hi (by rw [inter_assoc, inter_self])

theorem grade_mono (hq : D.Ideal Q) (hi : D.Ideal I) (sub : Q ⊆ I) (B : Finset X) :
    D.grade Q B ≤ D.grade I B := by
  refine (D.grade_le_iff hq).mpr fun j hj => le_trans ?_
    (D.term_le hi (D.active_mono sub hj))
  unfold term
  exact Nat.add_le_add_left (card_le_card (sdiff_subset_sdiff (D.active_mono sub)
    (Subset.refl _))) _

theorem grade_strict (hq : D.Ideal Q) (hi : D.Ideal I) (sub : Q ⊆ I)
    (new : ∃ i ∈ D.active I B, i ∉ Q) : D.grade Q B < D.grade I B := by
  obtain ⟨i,hi',ni⟩ := new
  by_cases ne : (D.active Q B).Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_mem_eq_sup _ ne (D.term Q B)
    rw [D.grade_eq hq,hmax]
    have out : i ∉ D.principal j :=
      fun h => ni (D.principal_sub hq (D.mem_active.mp hj).1 h)
    have lt : (D.active Q B \ D.principal j).card < (D.active I B \ D.principal j).card := by
      refine card_lt_card ⟨sdiff_subset_sdiff (D.active_mono sub) (Subset.refl _), ?_⟩
      exact fun h => ni (D.mem_active.mp (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hi',out⟩))).1).1
    exact lt_of_lt_of_le (Nat.add_lt_add_left lt _) (D.term_le hi (D.active_mono sub hj))
  · rw [D.grade_eq hq, not_nonempty_iff_eq_empty.mp ne, sup_empty]
    have pos := (D.mem_active.mp hi').2
    have bound := D.term_le hi hi'
    unfold term at bound
    change 0 < _
    omega

theorem grade_eq_iff (hq : D.Ideal Q) (hi : D.Ideal I) (sub : Q ⊆ I) :
    D.grade Q B = D.grade I B ↔ D.active I B ⊆ Q := by
  constructor
  · intro eq i h
    by_contra ni
    exact (D.grade_strict hq hi sub ⟨i,h,ni⟩).ne eq
  · intro h
    have eq : D.active Q B = D.active I B := by
      refine Subset.antisymm (D.active_mono sub) fun i hi' =>
        D.mem_active.mpr ⟨h hi',(D.mem_active.mp hi').2⟩
    rw [D.grade_eq hq, D.grade_eq hi, eq]
    refine Finset.sup_congr rfl fun j _ => ?_
    unfold term
    rw [eq]

end Diagram
end VCSimpler.FO.Unsigned.SupportGrade
