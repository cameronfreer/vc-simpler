module

public import VCSimpler.ReceiverOffsets

/-! # Nondetermining roots and finite-grade terminal covers -/

@[expose] public section

namespace VCSimpler.Reading.Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

theorem indices_inclusion (law : Lawful ξ l) {C D : Context ξ l} (h : C ≤ D) :
    indices D.point (Set.range C.point) = Finset.univ.image (inclusion h) := by
  ext i
  simp only [mem_indices,Set.mem_range,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,hj⟩ => ⟨j,D.injective law ((point_inclusion h j).trans hj)⟩,
    fun ⟨j,hj⟩ => ⟨j,(point_inclusion h j).symm.trans (congrArg _ hj)⟩⟩

theorem exists_nonminimal {C : Context ξ l} (h : ¬ Determines l (Set.range C.point) ξ) :
    ∃ (D : Context ξ l) (_ : C ≤ D),
      ¬ D.chart.tables.MinimalOver (finalTop D.chart.label) (indices D.point (Set.range C.point)) := by
  classical
  unfold Determines at h
  push Not at h
  obtain ⟨n,c,ys,occ,sub,hn⟩ := h
  exact ⟨⟨n,c,ys,occ⟩,sub,hn⟩

theorem grade_le_bound (C : Context ξ l) : (C.topGrade : ℕ∞) ≤ gradeBound ξ l :=
  le_iSup (fun D : Context ξ l => (D.topGrade : ℕ∞)) C

theorem limiting_le {x : M} (law : Lawful ξ l) (hx : l x = none) :
    limiting ξ l x ≤ gradeBound ξ l := by
  apply iSup_le
  intro C
  by_cases h : x ∈ Set.range C.point
  · obtain ⟨i,rfl⟩ := h
    rw [C.local_point law]
    exact (ENat.natCast_le_natCast.mpr (C.chart.tables.row_le_grade
      (mem_finalTop.mpr ((C.occurs.2 i).symm.trans hx)))).trans C.grade_le_bound
  · simp [localOffset,h]

theorem determining_grade (law : Lawful ξ l) (A : Context ξ l)
    (h : Determines l (Set.range A.point) ξ) : gradeBound ξ l = A.topGrade := by
  let := directed law
  refine le_antisymm (iSup_le fun C => ?_) A.grade_le_bound
  obtain ⟨D,a,c⟩ := exists_ge_ge A C
  have m := h _ D.chart D.point D.occurs a
  rw [indices_inclusion law a] at m
  apply ENat.natCast_le_natCast.mpr
  apply (grade_mono law c).trans_eq
  symm
  apply (chart_embeds law a).fixed_grade
  simpa only [Chart.Fixed,Chart.carrier,Finset.map_eq_image] using! m

theorem exists_full_grade (law : Lawful ξ l) (C : Context ξ l) {K : ℕ}
    (bound : gradeBound ξ l = K) : ∃ D ≥ C, D.topGrade = K := by
  have := nonempty_context law
  let := directed law
  have lt : gradeBound ξ l < ⊤ := bound ▸ ENat.natCast_lt_top _
  obtain ⟨E,he⟩ := ENat.exists_eq_iSup_of_lt_top lt
  obtain ⟨D,hc,hd⟩ := exists_ge_ge C E
  refine ⟨D,hc,ENat.natCast_inj.mp (le_antisymm (bound ▸ D.grade_le_bound) ?_)⟩
  rw [← bound,gradeBound,← he]
  exact_mod_cast grade_mono law hd

end VCSimpler.Reading.Context
