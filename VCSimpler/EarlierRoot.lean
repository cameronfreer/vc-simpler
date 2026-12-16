module

public import VCSimpler.TerminalCovers

/-! # Determining roots from dependencies on earlier points -/

public section

namespace VCSimpler.Reading

open Context

variable {M : Type} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

private theorem lift_top_thinning (law : Lawful ξ l) {C E : Context ξ l} (h : C ≤ E)
    {R} (hr : C.chart.tables.Thin R (finalTop C.chart.label)) :
    ∃ W, E.chart.tables.Thin W (finalTop E.chart.label) ∧
      ∀ i, inclusion h i ∈ W ↔ i ∈ R := by
  let f : Fin C.size ↪ Fin E.size := ⟨inclusion h,(chart_fits law h).1⟩
  have e : C.chart.Embeds E.chart f := chart_embeds law h
  have mapped := (e.order _ _).mp hr
  rw [← e.trace_top] at mapped
  obtain ⟨W,hw,trace⟩ := E.chart.legal.lift ((e.closed _).mp C.chart.tables.univ_closed) mapped
  refine ⟨W,hw,fun i => ?_⟩
  change f i ∈ W ↔ i ∈ R
  simpa only [Finset.mem_inter,Finset.mem_map',Finset.mem_univ,and_true] using
    Finset.ext_iff.mp trace (f i)

private theorem keep_of_minimal (law : Lawful ξ l) {D E : Context ξ l} (h : D ≤ E)
    {S : Set M} (hm : D.chart.tables.MinimalOver (finalTop D.chart.label) (indices D.point S))
    {W} (hw : E.chart.tables.Thin W (finalTop E.chart.label))
    (keep : ∀ i ∈ finalTop E.chart.label, E.point i ∈ S → i ∈ W)
    (i) (hi : i ∈ finalTop E.chart.label) (hd : E.point i ∈ Set.range D.point) : i ∈ W := by
  have e := chart_embeds law h
  have minimal := (e.minimal_map _ _).mpr hm
  rw [← e.trace_top] at minimal
  have thin := E.chart.legal.trace ((e.closed _).mp D.chart.tables.univ_closed) hw
  have whole := minimal _ thin (by
    refine Finset.Subset.antisymm
      (Finset.inter_subset_inter_right (Tables.subset_of_thin E.chart.legal thin)) ?_
    intro j hj
    simp only [Finset.mem_inter] at hj ⊢
    obtain ⟨⟨ht,hc⟩,hs⟩ := hj
    refine ⟨⟨keep j ht ?_,hc⟩,hs⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hs
    change E.point (inclusion h k) ∈ S
    rw [point_inclusion]
    exact mem_indices.mp hk)
  obtain ⟨k,hk⟩ := hd
  have mem := (Finset.ext_iff.mp whole i).mpr (Finset.mem_inter.mpr ⟨hi,Finset.mem_map.mpr
    ⟨k,Finset.mem_univ _,E.injective law ((point_inclusion h k).trans hk)⟩⟩)
  exact (Finset.mem_inter.mp mem).1

/-- If each point outside the seed lies in a chart minimal over earlier points,
then the seed determines every finite cover containing it. -/
theorem determines_of_earlier (law : Lawful ξ l) (idx : M → Ordinal.{0}) (seed : Set M)
    (step : ∀ x : M, x ∉ seed → ∃ D : Context ξ l, x ∈ Set.range D.point ∧
      D.chart.tables.MinimalOver (finalTop D.chart.label) (indices D.point {y | idx y < idx x})) :
    Determines l seed ξ := by
  let := Context.directed law
  have retain (α : Ordinal.{0}) : ∀ (C : Context ξ l), seed ⊆ Set.range C.point →
      ∀ R, C.chart.tables.Thin R (finalTop C.chart.label) →
      (∀ j ∈ finalTop C.chart.label, C.point j ∈ seed → j ∈ R) →
      ∀ i ∈ finalTop C.chart.label, idx (C.point i) = α → i ∈ R := by
    induction α using (wellFounded_lt (α := Ordinal.{0})).induction with
    | h α ih =>
      intro C sub R hr fixed i hi rank
      subst α
      by_cases hs : C.point i ∈ seed
      · exact fixed i hi hs
      obtain ⟨D,hd,hm⟩ := step _ hs
      obtain ⟨E,ce,de⟩ := exists_ge_ge C D
      obtain ⟨W,hw,trace⟩ := lift_top_thinning law ce hr
      have fixed' : ∀ j ∈ finalTop E.chart.label, E.point j ∈ seed → j ∈ W := by
        intro j hj hseed
        obtain ⟨k,hk⟩ := sub hseed
        have eq := E.injective law ((point_inclusion ce k).trans hk)
        rw [← eq,trace]
        refine fixed k ?_ (hk.symm ▸ hseed)
        rw [mem_finalTop,(chart_embeds law ce).label]
        exact (congrArg E.chart.label eq).trans (mem_finalTop.mp hj)
      apply (trace i).mp
      refine keep_of_minimal law de hm hw (fun j hj lt =>
        ih _ lt E (fun _ hx => ce (sub hx)) W hw fixed' j hj rfl) _ ?_ ?_
      · exact mem_finalTop.mpr (((chart_embeds law ce).label i).symm.trans (mem_finalTop.mp hi))
      · rwa [point_inclusion]
  intro n c xs occ sub R hr trace
  refine Finset.Subset.antisymm (Tables.subset_of_thin c.legal hr) ?_
  intro i hi
  refine retain _ ⟨n,c,xs,occ⟩ sub R hr ?_ i hi rfl
  intro j hj hs
  exact (Finset.mem_inter.mp ((Finset.ext_iff.mp trace j).mpr
    (Finset.mem_inter.mpr ⟨hj,mem_indices.mpr hs⟩))).1

end VCSimpler.Reading
