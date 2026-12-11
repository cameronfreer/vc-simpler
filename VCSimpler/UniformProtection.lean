module

public import VCSimpler.ProjectedJoin

/-! # Protecting an indexed child with uniform least row -/

@[expose] public section

namespace VCSimpler.Chart

variable {A C D X : Type} [DecidableEq A] [Fintype A] [DecidableEq C] [Fintype C]
  [DecidableEq D] [Fintype D] [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

theorem Embeds.trace_top {c : Chart C ξ} {d : Chart X ξ} {e : C ↪ X}
    (h : c.Embeds d e) : finalTop d.label ∩ carrier e = (finalTop c.label).map e := by
  ext x
  simp only [carrier,Finset.mem_inter,Finset.mem_map,Finset.mem_univ,true_and,mem_finalTop]
  constructor
  · rintro ⟨hx,i,rfl⟩; exact ⟨i,(h.label i).trans hx,rfl⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨(h.label i).symm.trans hi,i,rfl⟩

theorem Embeds.minimal_map {c : Chart C ξ} {d : Chart X ξ} {e : C ↪ X}
    (h : c.Embeds d e) (S V : Finset C) :
    d.tables.MinimalOver (S.map e) (V.map e) ↔ c.tables.MinimalOver S V := by
  constructor
  · intro hm W hw eq
    exact Finset.map_injective e (hm _ ((h.order ..).mp hw) (by simp only [← Finset.map_inter,eq]))
  · intro hm W hw eq
    obtain ⟨U,rfl⟩ := Tables.exists_map_of_subset e (Tables.subset_of_thin d.legal hw)
    rw [← Finset.map_inter,← Finset.map_inter] at eq
    exact congrArg (Finset.map e) (hm U ((h.order ..).mpr hw) (Finset.map_injective e eq))

variable {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ} {f : A ↪ C} {g : A ↪ D}

theorem Placement.uniform_top (p : Placement f g X) (hc : a.Embeds c f) (hd : a.Embeds d g)
    (full : d.tables.grade (finalTop d.label) ≤ c.tables.grade (finalTop c.label))
    (nm : ¬ c.tables.MinimalOver (finalTop c.label) (carrier f))
    (uniform : ∀ i ∈ finalTop c.label, c.tables.row (finalTop c.label) i = c.tables.grade (finalTop c.label)) :
    (p.input hc hd).amalgam.tables.MinimalOver (finalTop (p.input hc hd).amalgam.label) (carrier p.left) := by
  let u := p.input hc hd
  let T := finalTop u.amalgam.label
  let S := finalTop c.label
  let L := c.piece p.left
  have hl : c.Embeds u.amalgam p.left := embeds_of_exact _ _ _ u.exact_left
  have hr : d.Embeds u.amalgam p.right := embeds_of_exact _ _ _ u.exact_right
  have inside : S.map p.left ⊆ carrier p.left := Finset.map_subset_map.mpr (Finset.subset_univ _)
  have cut : L.cut T = S.map (ontoCarrier p.left).toEmbedding :=
    ((Piece.cut_eq_iff _).mpr (hl.trace_top.trans (Finset.inter_eq_left.mpr inside).symm)).trans (c.cut_map ..)
  have overlap : (p.join hc hd).overlap = (carrier f).map p.left := p.meet.trans (Finset.map_map ..).symm
  have grade := c.piece_grade_trace _ hl.trace_top
  have gR := d.piece_grade_trace _ hr.trace_top
  apply u.labelData.protects_left T rfl
  · intro hm
    apply nm
    change (c.onImage p.left).tables.MinimalOver (L.cut T) (L.cut (p.join hc hd).overlap) at hm
    rw [cut,overlap,c.cut_map] at hm
    exact ((c.image_embeds p.left).minimal_map ..).mp hm
  · change L.grade T = max (L.grade T) ((d.piece p.right).grade T)
    exact (max_eq_left (gR.trans_le (full.trans grade.ge))).symm
  · intro x hx hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (hl.trace_top ▸ Finset.mem_inter.mpr ⟨hx,hs⟩)
    change L.row T ((ontoCarrier p.left i).val) = L.grade T
    rw [L.row_on T (ontoCarrier p.left i),cut]
    change (c.onImage p.left).tables.row _ ((ontoCarrier p.left).toEmbedding i) = _
    rw [← (c.image_embeds p.left).row S i hi]
    exact (uniform _ hi).trans grade.symm

end VCSimpler.Chart
