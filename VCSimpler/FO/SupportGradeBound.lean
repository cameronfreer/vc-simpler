module

public import VCSimpler.FO.SupportGradeBinary

/-! # Counting fresh points and surviving generators

We bound each summand of the grade separately. The principal ideal
pays for the local grade and the possible extra point. Every active
index outside it supplies another distinct point.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportGrade.Diagram
open Finset UnsignedCode

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  (D : Diagram ι X) {I P Q : Finset ι} {i j : ι} {A B W : Finset X}

theorem active_card_bound (hq : D.Ideal Q) (hi : D.Ideal I) (sub : Q ⊆ I)
    (B : Finset X) :
    (B ∩ D.carrier Q).card + (D.active I B \ Q).card ≤ (B ∩ D.carrier I).card := by
  refine D.ideal_induction (motive := fun P =>
    (B ∩ D.carrier Q).card + (D.active P B \ Q).card ≤ (B ∩ D.carrier P).card)
    hq hi sub ?_ ?_
  · have incl : D.active Q B ⊆ Q := fun _ h => (D.mem_active.mp h).1
    simp [Finset.sdiff_eq_empty_iff_subset.mpr incl]
  intro P j hp _ out _ _ ih
  have incl := inter_subset_inter_left (s := B) (D.carrier_mono (subset_insert j P))
  by_cases l : D.a B j < D.d B j
  · obtain ⟨x,xb,xd,xr⟩ := D.active_fresh l
    have fresh := D.fresh_outside hp out xd xr
    have lt : (B ∩ D.carrier P).card < (B ∩ D.carrier (insert j P)).card := by
      refine card_lt_card ⟨incl, fun rev => fresh (mem_inter.mp (rev ?_)).2⟩
      exact mem_inter.mpr ⟨xb,D.cell_sub (mem_insert_self _ _) xd⟩
    have small : D.active (insert j P) B \ Q ⊆ insert j (D.active P B \ Q) := by
      intro i h
      obtain ⟨m,n⟩ := mem_sdiff.mp h
      obtain ⟨mi,li⟩ := D.mem_active.mp m
      rcases mem_insert.mp mi with rfl | mi
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨D.mem_active.mpr ⟨mi,li⟩,n⟩)
    have count := (card_le_card small).trans (card_insert_le _ _)
    omega
  · have same : D.active (insert j P) B = D.active P B := by
      simp [active,filter_insert,l]
    rw [same]
    exact ih.trans (card_le_card incl)

variable {D} (h : D.Coherent)
include h

theorem Coherent.grade_root (j : ι) (B : Finset X) :
    D.grade (D.pred j) (B ∩ D.root j) = D.a B j := by
  have trace : B ∩ D.root j ⊆ D.carrier (D.pred j) :=
    inter_subset_right.trans (D.root_sub (Subset.refl _))
  rw [← D.grade_of_subset (D.ideal_pred j) (D.ideal_principal j)
    (subset_insert j (D.pred j)) trace]
  exact h.grade_cell (D.ideal_principal j) (mem_insert_self _ _)
    (inter_subset_right.trans (D.root_sub_cell j))

theorem Coherent.principal_bound (j : ι) (B : Finset X) :
    D.d B j + (if D.grade (D.pred j) B > D.a B j then 1 else 0) ≤
      (B ∩ D.carrier (D.principal j)).card := by
  have old : D.d B j ≤ (B ∩ D.cell j).card := D.data.bound _
  have small : B ∩ D.cell j ⊆ B ∩ D.carrier (D.principal j) :=
    inter_subset_inter_left (D.cell_sub (mem_insert_self _ _))
  split
  · rename_i lt
    suffices diff : B ∩ D.cell j ⊂ B ∩ D.carrier (D.principal j) from
      Nat.succ_le_of_lt (old.trans_lt (card_lt_card diff))
    refine ⟨small, fun rev => lt.ne ?_⟩
    have part : B ∩ D.carrier (D.pred j) ⊆ D.cell j :=
      ((inter_subset_inter_left (D.carrier_mono (subset_insert j (D.pred j)))).trans
        rev).trans inter_subset_right
    have eq : B ∩ D.carrier (D.pred j) = B ∩ D.root j :=
      (inter_eq_left.mpr part).symm.trans
        (D.inter_carrier_cell (D.ideal_pred j) (D.irrefl j) (Subset.refl _))
    rw [← h.grade_root j B, ← D.grade_trace (D.ideal_pred j) B, eq]
  · exact old.trans (card_le_card small)

theorem Coherent.grade_bound (hi : D.Ideal I) (B : Finset X) :
    D.grade I B ≤ (B ∩ D.carrier I).card := by
  refine (D.grade_le_iff hi).mpr fun j hj => ?_
  have sub := D.principal_sub hi (D.mem_active.mp hj).1
  exact (Nat.add_le_add_right (h.principal_bound j B) _).trans
    (D.active_card_bound (D.ideal_principal j) hi sub B)

theorem Coherent.grade_le_card (hi : D.Ideal I) (B : Finset X) :
    D.grade I B ≤ B.card :=
  (h.grade_bound hi B).trans (card_le_card inter_subset_left)

theorem Coherent.grade_zero_iff (hi : D.Ideal I) :
    D.grade I B = 0 ↔ B ∩ D.carrier I = ∅ := by
  refine ⟨fun e => ?_, fun empty => by rw [← D.grade_trace hi B,empty,D.grade_empty hi]⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨xb,xi⟩ := mem_inter.mp hx
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp xi
  have z := Nat.eq_zero_of_le_zero ((h.d_le_grade hi hj B).trans e.le)
  have mem : x ∈ B ∩ D.cell j := mem_inter.mpr ⟨xb,xj⟩
  rw [(D.data.grade_zero_iff _).mp z] at mem
  exact notMem_empty _ mem

theorem Coherent.grade_pos (hi : D.Ideal I) (b : B ⊆ D.carrier I) (ne : B.Nonempty) :
    0 < D.grade I B := by
  apply Nat.pos_of_ne_zero
  intro eq
  exact ne.ne_empty ((inter_eq_left.mpr b).symm.trans ((h.grade_zero_iff hi).mp eq))

omit h in
theorem grade_eq_active_card (hi : D.Ideal I)
    (seeds : ∀ j ∈ D.active I B, D.pred j = ∅ ∧ D.d B j = 1) :
    D.grade I B = (D.active I B).card := by
  have value (j) (hj : j ∈ D.active I B) : D.term I B j = (D.active I B).card := by
    obtain ⟨empty,one⟩ := seeds j hj
    have zero : D.grade ∅ B = 0 := by rw [D.grade_eq D.ideal_empty]; simp [active]
    have cnt := card_erase_add_one hj
    simp only [term, principal, empty, one, zero, gt_iff_lt, Nat.not_lt_zero,
      ↓reduceIte, Nat.add_zero, insert_empty_eq, sdiff_singleton_eq_erase]
    omega
  by_cases ne : (D.active I B).Nonempty
  · obtain ⟨j,hj⟩ := ne
    exact le_antisymm ((D.grade_le_iff hi).mpr (fun i ai => (value i ai).le))
      ((value j hj).ge.trans (D.term_le hi hj))
  rw [D.grade_eq hi, not_nonempty_iff_eq_empty.mp ne]
  simp

omit h in
/-- Section 3: remaining singleton generators count once each. All other
cells contribute zero whenever their remaining grades match their roots. -/
theorem grade_remaining (hi : D.Ideal I) (generators : Finset ι)
    (seed : ∀ j ∈ generators, D.pred j = ∅ ∧ (D.cell j).card = 1)
    (lifted : ∀ j ∈ I, j ∉ generators → D.d B j = D.a B j) :
    D.grade I B = ((I ∩ generators).filter fun j => (B ∩ D.cell j).Nonempty).card := by
  have isSeed (j) (hj : j ∈ D.active I B) : j ∈ generators := by
    obtain ⟨ji,lt⟩ := D.mem_active.mp hj
    by_contra no
    exact lt.ne (lifted j ji no).symm
  have count : D.active I B = (I ∩ generators).filter fun j => (B ∩ D.cell j).Nonempty := by
    ext j
    constructor
    · intro hj
      obtain ⟨ji,lt⟩ := D.mem_active.mp hj
      obtain ⟨x,xb,xd,_⟩ := D.active_fresh lt
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨ji,isSeed j hj⟩,x,mem_inter.mpr ⟨xb,xd⟩⟩
    · intro hj
      obtain ⟨ji,ne⟩ := mem_filter.mp hj
      obtain ⟨ji,sj⟩ := mem_inter.mp ji
      have zero : D.a B j = 0 := by simp [a,root,(seed j sj).1,D.data.empty]
      refine D.mem_active.mpr ⟨ji,?_⟩
      rw [zero]
      exact Nat.pos_of_ne_zero (fun e => ne.ne_empty ((D.data.grade_zero_iff _).mp e))
  rw [← count]
  refine grade_eq_active_card hi fun j hj => ?_
  obtain ⟨empty,one⟩ := seed j (isSeed j hj)
  have lo := (D.mem_active.mp hj).2
  have up : D.d B j ≤ 1 := (D.data.bound _).trans ((card_le_card inter_subset_right).trans one.le)
  exact ⟨empty,by omega⟩

end VCSimpler.FO.Unsigned.SupportGrade.Diagram
