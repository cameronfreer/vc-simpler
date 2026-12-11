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
