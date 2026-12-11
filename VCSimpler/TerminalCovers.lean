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

theorem offset_le_grade (law : Lawful ξ l) (C : Context ξ l) (x : M) :
    C.localOffset x ≤ C.topGrade := by
  classical
  by_cases hx : x ∈ Set.range C.point
  · obtain ⟨i,rfl⟩ := hx
    rw [local_point law]
    by_cases ht : i ∈ finalTop C.chart.label
    · exact_mod_cast C.chart.tables.row_le_grade ht
    · rw [C.chart.tables.row_outside ht]; exact bot_le
  · simp [localOffset,hx]

theorem limiting_le_bound (law : Lawful ξ l) (x : M) :
    limiting ξ l x ≤ gradeBound ξ l :=
  iSup_le fun C => (offset_le_grade law C x).trans C.grade_le_bound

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

theorem limiting_of_bounded_grade (law : Lawful ξ l) {K : ℕ} (bound : gradeBound ξ l = K)
    (noSeed : ∀ C : Context ξ l, ¬ Determines l (Set.range C.point) ξ)
    {x : M} (ht : l x = none) : limiting ξ l x = K := by
  classical
  obtain ⟨C,sub⟩ := exists_cover law (fun _ : Unit => x)
  obtain ⟨D,hc,gd⟩ := exists_full_grade law C bound
  obtain ⟨i,hi⟩ := hc (sub ⟨(),rfl⟩)
  change D.point i = x at hi
  have it : i ∈ finalTop D.chart.label := mem_finalTop.mpr ((D.occurs.2 i).symm.trans (hi ▸ ht))
  obtain ⟨E,he,hn⟩ := exists_nonminimal (noSeed D)
  rw [indices_inclusion law he] at hn
  have fits := chart_fits law he
  have full : E.topGrade = K := le_antisymm (by exact_mod_cast E.grade_le_bound.trans_eq bound)
    (gd ▸ grade_mono law he)
  have eq := fits.grade (finalTop D.chart.label)
  rw [top_trace he] at eq
  have row := E.chart.legal.nonminimal ((fits.2.1 _).mp D.chart.tables.univ_closed) hn
    (eq.trans (gd.trans full.symm)) (inclusion he i)
    (top_trace he ▸ Finset.mem_image_of_mem _ it)
  refine le_antisymm ((limiting_le_bound law x).trans_eq bound) ?_
  have witness := le_iSup (fun B : Context ξ l => B.localOffset x) E
  rw [← hi,← point_inclusion he i,E.local_point law,row] at witness
  simpa only [point_inclusion,hi,← full,topGrade,limiting] using witness

end VCSimpler.Reading.Context
