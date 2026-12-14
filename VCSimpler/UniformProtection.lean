module

public import VCSimpler.ProjectedJoin
public import VCSimpler.NamedRestriction

/-! # Protecting an indexed child with uniform least row -/

@[expose] public section

namespace VCSimpler.Chart

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {A C D X : Type} [DecidableEq A] [Fintype A] [DecidableEq C] [Fintype C]
  [DecidableEq D] [Fintype D] [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

theorem start_eq_top (c : Chart C ξ) : startingMask c.label ξ = finalTop c.label := by
  rw [← c.top_after_projection le_rfl]
  exact congrArg finalTop (funext c.visible)

theorem Embeds.trace_top {c : Chart C ξ} {d : Chart X ξ} {e : C ↪ X}
    (h : c.Embeds d e) : finalTop d.label ∩ carrier e = (finalTop c.label).map e := by
  simpa only [start_eq_top] using h.trace_start ξ

theorem Embeds.tables_eq {c : Chart C ξ} {d : Chart X ξ} {e : C ↪ X}
    (h : c.Embeds d e) :
    c.tables = d.tables.pullback e ((h.closed _).mp c.tables.univ_closed) :=
  Tables.ext_data h.closed h.order h.row

theorem Embeds.restrict_top_row {c : Chart C ξ} {d : Chart X ξ} {e : C ↪ X}
    (h : c.Embeds d e) :
    c.tables.Lawful (finalTop c.label) (fun i => ↑(d.tables.row (finalTop d.label) (e i))) := by
  have hv := (h.closed _).mp c.tables.univ_closed
  rw [h.tables_eq]
  apply d.tables.lawful_pullback e hv (r := fun i => ↑(d.tables.row (finalTop d.label) i))
  rw [← h.trace_top]
  exact d.legal.row_lawful hv

theorem Embeds.minimal_map {c : Chart C ξ} {d : Chart X ξ} {e : C ↪ X}
    (h : c.Embeds d e) (S V : Finset C) :
    d.tables.MinimalOver (S.map e) (V.map e) ↔ c.tables.MinimalOver S V := by
  rw [h.tables_eq]
  exact (Tables.minimal_pullback_iff d.tables e _ d.legal S V).symm

variable {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ} {f : A ↪ C} {g : A ↪ D}

noncomputable abbrev atGrade (c : Chart C ξ) (β : Ordinal.{0}) :=
  c.tables.grade (startingMask c.label β)

noncomputable abbrev topGrade (c : Chart C ξ) := c.tables.grade (finalTop c.label)

def Flat (c : Chart C ξ) := ∀ i ∈ finalTop c.label, c.tables.row (finalTop c.label) i = c.topGrade

def Fixed (c : Chart C ξ) (f : A ↪ C) := c.tables.MinimalOver (finalTop c.label) (carrier f)

theorem atGrade_self (c : Chart C ξ) : c.atGrade ξ = c.topGrade := by
  exact congrArg c.tables.grade c.start_eq_top

theorem Embeds.atGrade_le (h : a.Embeds c f) (β) : a.atGrade β ≤ c.atGrade β := by
  unfold atGrade
  rw [h.grade_map,← h.trace_start]
  exact Tables.grade_trace_le c.legal ((h.closed _).mp a.tables.univ_closed)

omit [DecidableEq D] in
theorem Embeds.fixed_comp {e : D ↪ A} (h : a.Embeds c f) :
    c.Fixed (e.trans f) ↔ c.Fixed f ∧ a.Fixed e := by
  have sub : carrier (e.trans f) ⊆ carrier f := by
    unfold carrier; rw [← Finset.map_map]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  unfold Fixed
  erw [Tables.minimalOver_iff_factor c.legal ((h.closed _).mp a.tables.univ_closed) sub,
    h.trace_top,carrier,← Finset.map_map,h.minimal_map]
  rfl

theorem Embeds.fixed_grade (h : a.Embeds c f) (m : c.Fixed f) : a.topGrade = c.topGrade := by
  unfold topGrade
  rw [h.grade_map,← h.trace_top]
  exact (c.legal.minimal ((h.closed _).mp a.tables.univ_closed) m).1

theorem Embeds.fixed_flat (h : a.Embeds c f) (m : c.Fixed f) : a.Flat ↔ c.Flat := by
  have eq (i) (hi : i ∈ finalTop a.label) :
      c.tables.row (finalTop c.label) (f i) = a.tables.row (finalTop a.label) i := by
    erw [(c.legal.minimal ((h.closed _).mp a.tables.univ_closed) m).2 _
      (h.trace_top ▸ Finset.mem_map_of_mem _ hi), h.trace_top, ← h.row _ _ hi]
  constructor
  · intro flat i hi
    by_contra ne
    have low := ENat.natCast_lt_natCast.mpr (lt_of_le_of_ne (c.tables.row_le_grade hi) ne)
    obtain ⟨x,hx,lt⟩ := Tables.minimal_trace_sees_low m
      (Tables.permitted_lawful (e := fun j => ↑(c.tables.row (finalTop c.label) j))
        c.legal (Or.inl fun _ _ => rfl)) le_rfl ⟨i,hi,low⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp (h.trace_top ▸ hx)
    exact (ENat.natCast_lt_natCast.mp lt).ne ((eq t ht).trans ((flat t ht).trans (h.fixed_grade m)))
  · intro flat i hi
    have mem := (Finset.mem_inter.mp (h.trace_top ▸ Finset.mem_map_of_mem _ hi)).1
    exact (eq i hi).symm.trans ((flat _ mem).trans (h.fixed_grade m).symm)

omit [DecidableEq A] in
theorem Embeds.piece_minimal {G : Chart X ξ} {e : C ↪ X} (h : c.Embeds G e)
    {V} (hv : V = (carrier f).map e) :
    (c.piece e).minimal (finalTop G.label) V ↔ c.Fixed f := by
  have inside := Finset.map_subset_map (f := e) |>.mpr (Finset.subset_univ (finalTop c.label))
  have cut := (Piece.cut_eq_iff (c.piece e)).mpr (h.trace_top.trans (Finset.inter_eq_left.mpr inside).symm)
  unfold Piece.minimal
  rw [cut,hv,c.cut_map,c.cut_map]
  exact (c.image_embeds e).minimal_map ..

theorem Embeds.piece_flat {G : Chart X ξ} {e : C ↪ X} (h : c.Embeds G e) (flat : c.Flat) :
    ∀ x ∈ finalTop G.label, x ∈ carrier e →
      (c.piece e).row (finalTop G.label) x = (c.piece e).grade (finalTop G.label) := by
  have inside := Finset.map_subset_map (f := e) |>.mpr (Finset.subset_univ (finalTop c.label))
  have cut := (Piece.cut_eq_iff (c.piece e)).mpr (h.trace_top.trans (Finset.inter_eq_left.mpr inside).symm)
  intro x hx hs
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (h.trace_top ▸ Finset.mem_inter.mpr ⟨hx,hs⟩)
  rw [c.piece_grade_trace _ h.trace_top]
  change (c.piece e).row _ ((ontoCarrier e i).val) = _
  rw [(c.piece e).row_on _ (ontoCarrier e i),cut,c.cut_map]
  exact ((c.image_embeds e).row _ _ hi).symm.trans (flat i hi)

end VCSimpler.Chart
