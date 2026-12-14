module

public import VCSimpler.UnionTables
public import VCSimpler.UnionMinimal

/-! # Local tests imply the global profile laws on the free union -/

@[expose] public section

namespace VCSimpler.BinaryJoin

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X] [Fintype X] {J : BinaryJoin X}
  {m : J.Marks} {rows : J.Rows}

structure SideLaws (J : BinaryJoin X) (m : J.Marks) (rows : J.Rows) (C : Piece X) : Prop where
  minimal {B} : J.MinimalOver m B C.points → C.grade B = (J.tables m rows).grade B ∧
    ∀ x ∈ B, x ∈ C.points → rows.entry B x = C.row B x
  nonminimal {B} : ¬ J.MinimalOver m B C.points → C.grade B = (J.tables m rows).grade B →
    ∀ x ∈ B, x ∈ C.points → rows.entry B x = C.grade B

namespace SideLaws

variable {C : Piece X} (s : J.SideLaws m rows C)
include s

theorem contained {B : Finset X} (hb : B ⊆ C.points) :
    C.grade B = (J.tables m rows).grade B ∧ ∀ x ∈ B, rows.entry B x = C.row B x := by
  have hm : J.MinimalOver m B C.points := by
    intro W hw he
    simpa only [Finset.inter_eq_left.mpr ((J.subset_of_le hw).trans hb),
      Finset.inter_eq_left.mpr hb] using he
  exact ⟨(s.minimal hm).1, fun x hx => (s.minimal hm).2 x hx (hb hx)⟩

theorem transfer_lawful
    (ord : ∀ {W B : Finset X}, W ⊆ C.points → B ⊆ C.points → C.thin W B → (J.order m).le W B)
    {B} (hb : B ⊆ C.points) {r} (h : C.lawful B r) : (J.tables m rows).Lawful B r := by
  obtain ⟨grade,entry⟩ := s.contained hb
  obtain ⟨cap,start,step⟩ := C.lawful_iff.mp h
  have sub (n : ℕ) : Tables.threshold B r n ⊆ C.points := fun _ hx => hb (Tables.mem_threshold.mp hx).1
  refine ⟨?_,?_,?_⟩
  · rcases cap with least | uniform
    · exact Or.inl fun x hx => by
        rw [← grade]; exact (least x hx (hb hx)).trans (congrArg Nat.cast (entry x hx).symm)
    · exact Or.inr fun x hx => by rw [← grade]; exact uniform x hx (hb hx)
  · rw [← grade]; exact ord (sub _) hb start
  · intro n hn; exact ord (sub _) (sub _) (step n (grade.le.trans hn))

theorem minimal_inside {B V} (hv : C.closed V) (hm : J.MinimalOver m B C.points)
    (ht : C.minimal B V) :
    (J.tables m rows).grade (B ∩ V) = (J.tables m rows).grade B ∧
      ∀ x ∈ B ∩ V, rows.entry B x = rows.entry (B ∩ V) x := by
  obtain ⟨hg,he⟩ := s.contained (B := B ∩ V) (Finset.inter_subset_right.trans hv.1)
  obtain ⟨hbig,ebig⟩ := s.minimal hm
  exact ⟨hg.symm.trans ((C.minimal_grade hv ht).trans hbig), fun x hx =>
    (ebig x (Finset.mem_inter.mp hx).1 (hv.1 (Finset.mem_inter.mp hx).2)).trans
      ((C.minimal_row hv ht hx).trans (he x hx).symm)⟩

theorem uniform_inside {B V} (hv : C.closed V) (hn : ¬(J.MinimalOver m B C.points ∧ C.minimal B V))
    (hg : (J.tables m rows).grade (B ∩ V) = (J.tables m rows).grade B)
    (le_grade : C.grade B ≤ (J.tables m rows).grade B) :
    ∀ x ∈ B ∩ V, rows.entry B x = (J.tables m rows).grade B := by
  have he := (s.contained (B := B ∩ V) (Finset.inter_subset_right.trans hv.1)).1.trans hg
  have hfull := le_antisymm le_grade (he.ge.trans (C.grade_restrict hv B))
  intro x hx
  obtain ⟨hxB,hxV⟩ := Finset.mem_inter.mp hx
  by_cases hm : J.MinimalOver m B C.points
  · rw [(s.minimal hm).2 x hxB (hv.1 hxV), ← hfull]
    let y : C.points := ⟨x,hv.1 hxV⟩
    rw [C.row_on B y]
    exact C.legal.nonminimal hv.2 (fun h => hn ⟨hm,h⟩)
      (by simpa only [Piece.grade, ← C.cut_inter] using he.trans hfull.symm) y
      (by simpa only [← C.cut_inter,C.mem_cut] using hx)
  · exact (s.nonminimal hm hfull x hxB (hv.1 hxV)).trans hfull

end SideLaws

theorem legal_of_side_laws (sl : J.SideLaws m rows J.left) (sr : J.SideLaws m rows J.right)
    (self : ∀ B, (J.tables m rows).Lawful B (fun x => ↑(rows.entry B x))) :
    (J.tables m rows).Legal := by
  refine ⟨fun h => J.trace_closed m h,fun h => J.lift_closed m h,?_,?_,?_⟩
  · intro V B hv
    rcases hv with rfl | hl | hr
    · rw [Finset.inter_univ]; exact self B
    · apply sl.transfer_lawful (fun hw hb => (J.order_left m hw hb).mpr) (Finset.inter_subset_right.trans hl.1)
      apply J.left.restrict_lawful hl
      exact J.left.lawful_congr (fun x hx _ => (rows.entry_on hx).symm) (rows.compatible B).1
    · apply sr.transfer_lawful (fun hw hb => (J.order_right m hw hb).mpr) (Finset.inter_subset_right.trans hr.1)
      apply J.right.restrict_lawful hr
      exact J.right.lawful_congr (fun x hx _ => (rows.entry_on hx).symm) (rows.compatible B).2.1
  · intro V B hv hm
    rcases hv with rfl | hl | hr
    · simp only [Finset.inter_univ, true_and, implies_true]
    · obtain ⟨hs,ht⟩ := (J.minimal_factor_left m hl.1).mp hm
      exact sl.minimal_inside hl hs ht
    · obtain ⟨hs,ht⟩ := (J.minimal_factor_right m hr.1).mp hm
      exact sr.minimal_inside hr hs ht
  · intro V B hv hn hg
    rcases hv with rfl | hl | hr
    · exact (hn (fun W _ eq => by simpa only [Finset.inter_univ] using eq)).elim
    · exact sl.uniform_inside hl (fun h => hn ((J.minimal_factor_left m hl.1).mpr h)) hg
        ((J.tables_grade m rows B).symm ▸ le_max_left ..)
    · exact sr.uniform_inside hr (fun h => hn ((J.minimal_factor_right m hr.1).mpr h)) hg
        ((J.tables_grade m rows B).symm ▸ le_max_right ..)

end VCSimpler.BinaryJoin
