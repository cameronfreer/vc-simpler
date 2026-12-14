module

public import VCSimpler.Profile

public section

namespace VCSimpler.Tables

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {α : Type} [DecidableEq α] [Fintype α] {p : Tables α}

/-- Minimize among all witnesses to one prescribed trace. -/
theorem exists_minimal_trace {B V R : Finset α}
    (h : ∃ W, p.Thin W B ∧ W ∩ V = R) :
    ∃ W, p.Thin W B ∧ W ∩ V = R ∧ p.MinimalOver W V := by
  classical
  let _ := p.order
  let s : Set (Finset α) := {W | p.Thin W B ∧ W ∩ V = R}
  obtain ⟨W, hW, hmin⟩ := s.toFinite.exists_minimal h
  refine ⟨W, hW.1, hW.2, fun Z hZ ht => p.order.le_antisymm _ _ hZ ?_⟩
  exact hmin ⟨p.order.le_trans _ _ _ hZ hW.1, ht.trans hW.2⟩ hZ

theorem empty_thin (h : p.Legal) (B : Finset α) : p.Thin ∅ B := by
  obtain ⟨W, hw, _, hm⟩ := exists_minimal_trace (p := p) (B := B) (V := ∅) (R := ∅)
    ⟨B, p.order.le_refl _, Finset.inter_empty _⟩
  have hg := (h.minimal p.empty_closed hm).1
  have he : W = ∅ := p.grade_eq_zero_iff.mp (by simpa using hg.symm)
  simpa [he] using hw

theorem subset_of_thin (h : p.Legal) {W B : Finset α} (hw : p.Thin W B) : W ⊆ B := by
  intro x hx
  by_contra hn
  have hwx : W ∩ {x} = {x} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hx)
  have hbx : B ∩ {x} = ∅ := by ext y; simp; aesop
  have ht := h.trace (p.singleton_closed x) hw
  rw [hwx, hbx] at ht
  have he := p.order.le_antisymm _ _ ht (empty_thin h {x})
  simp at he

theorem MinimalOver.mono {B V Y} (hm : p.MinimalOver B V) (sub : V ⊆ Y) :
    p.MinimalOver B Y := by
  intro W hw ht
  apply hm W hw
  simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr sub] using congrArg (· ∩ V) ht

theorem minimalOver_iff_factor (h : p.Legal) {B Y V : Finset α}
    (hy : p.closed Y) (hv : V ⊆ Y) :
    p.MinimalOver B V ↔ p.MinimalOver B Y ∧ p.MinimalOver (B ∩ Y) V := by
  have cut (S : Finset α) : S ∩ Y ∩ V = S ∩ V := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hv]
  constructor
  · intro hm
    refine ⟨hm.mono hv,fun R hr ht => ?_⟩
    obtain ⟨W, hw, hwr⟩ := h.lift hy hr
    have he : W = B := hm W hw (by simpa only [← hwr, cut] using ht)
    simpa [he] using hwr.symm
  · rintro ⟨hby, hyv⟩ W hw ht
    exact hby W hw (hyv _ (h.trace hy hw) (by simpa only [cut] using ht))

/-- The least row bounds every lawful block from below. -/
theorem Lawful.row_le {B r} (hr : p.Lawful B r) {i} (hi : i ∈ B) : ↑(p.row B i) ≤ r i := by
  rcases hr.cap with h | h
  · exact (h i hi).ge.trans (min_le_left ..)
  · exact (ENat.natCast_le_natCast.mpr (p.row_le_grade hi)).trans ((h i hi).ge.trans (min_le_left ..))

/-- Row entries can only increase when a chart is enlarged. -/
theorem row_trace_le (h : p.Legal) {V B : Finset α} (hv : p.closed V)
    {x : α} (hx : x ∈ B ∩ V) : p.row (B ∩ V) x ≤ p.row B x :=
  ENat.natCast_le_natCast.mp ((h.row_lawful hv).row_le hx)

theorem grade_trace_le (h : p.Legal) {V B : Finset α} (hv : p.closed V) :
    p.grade (B ∩ V) ≤ p.grade B :=
  Finset.sup_le fun _ hx => (row_trace_le h hv hx).trans (p.row_le_grade (Finset.mem_inter.mp hx).1)

end VCSimpler.Tables
