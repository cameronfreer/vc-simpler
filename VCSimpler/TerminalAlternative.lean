module

public import VCSimpler.CanonicalReceiver
public import VCSimpler.FitDonor
public import VCSimpler.TerminalCount

/-! # Every terminal receiver has a determining root or is generic within its grade bound -/

@[expose] public section

namespace VCSimpler.Reading

open Coding Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

namespace Context

theorem indices_mapped (law : Lawful ξ l) {A C D : Context ξ l} (ac : A ≤ C) (cd : C ≤ D) :
    (indices C.point (Set.range A.point)).map ⟨inclusion cd,(chart_fits law cd).1⟩ =
      indices D.point (Set.range A.point) := by
  ext i
  simp only [Finset.mem_map,mem_indices,Set.mem_range,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j,⟨t,ht⟩,rfl⟩; exact ⟨t,ht.trans (point_inclusion cd j).symm⟩
  · rintro ⟨t,ht⟩
    refine ⟨inclusion ac t,⟨t,(point_inclusion ac t).symm⟩,D.injective law ?_⟩
    rw [point_inclusion,point_inclusion,ht]

theorem nonminimal_persists (law : Lawful ξ l) {A C D : Context ξ l} (ac : A ≤ C) (cd : C ≤ D)
    (hn : ¬ C.chart.tables.MinimalOver (finalTop C.chart.label) (indices C.point (Set.range A.point))) :
    ¬ D.chart.tables.MinimalOver (finalTop D.chart.label) (indices D.point (Set.range A.point)) := by
  let e : Fin C.size ↪ Fin D.size := ⟨inclusion cd,(chart_fits law cd).1⟩
  have emb : C.chart.Embeds D.chart e := (chart_fits law cd).embeds_of_labels (fun i => (label_inclusion cd i).symm)
  have sub : indices D.point (Set.range A.point) ⊆ carrier e := by
    rw [← indices_mapped law ac cd]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  intro hm
  have smaller := ((Tables.minimalOver_iff_factor D.chart.legal ((emb.closed _).mp C.chart.tables.univ_closed) sub).mp hm).2
  change D.chart.tables.MinimalOver (finalTop D.chart.label ∩ carrier e) _ at smaller
  rw [emb.trace_top,← indices_mapped law ac cd] at smaller
  exact hn ((emb.minimal_map ..).mp smaller)

theorem grade_witness (law : Lawful ξ l) (C : Context ξ l) {j : ℕ} (hj : (j : ℕ∞) ≤ gradeBound ξ l) :
    ∃ D ≥ C, j ≤ D.topGrade := by
  cases eq : gradeBound ξ l using ENat.recTopCoe with
  | top =>
    obtain ⟨B,gt⟩ := iSup_eq_top.mp eq (j : ℕ∞) (ENat.natCast_lt_top _)
    have := directed law
    obtain ⟨D,hc,hb⟩ := exists_ge_ge C B
    exact ⟨D,hc,(ENat.natCast_lt_natCast.mp gt).le.trans (grade_mono law hb)⟩
  | coe K =>
    obtain ⟨D,hc,gd⟩ := exists_full_grade law C eq
    exact ⟨D,hc,gd ▸ ENat.natCast_le_natCast.mp (hj.trans_eq eq)⟩

end Context

theorem exact_of_limiting (rec : Receiver ξ l)
    (noSeed : ∀ C : Context ξ l, ¬ Determines l (Set.range C.point) ξ)
    (limit : ∀ x, l x = none → limiting ξ l x = gradeBound ξ l) :
    ExactAbove l ∅ (boundedClass ξ (gradeBound ξ l)) := by
  classical
  intro n a xs occ _ k D fit labels
  let j := D.tables.grade (finalTop D.label)
  constructor
  · rintro ⟨ys,found⟩
    exact (⟨_,D,Fin.append xs ys,found⟩ : Context ξ l).grade_le_bound
  · intro allowed
    suffices p : OnePoint ξ l False (gradeBound ξ l) from
      p.finite rec.1 (fit.embeds_of_labels labels) False.elim allowed occ
    intro n a D hd _ allowed xs occ
    let j := D.topGrade
    let A : Context ξ l := ⟨_,a,xs,occ⟩
    obtain ⟨B,ab,hn⟩ := exists_nonminimal (noSeed A)
    obtain ⟨E,be,high⟩ := grade_witness rec.1 B (j := j) allowed
    let tops := (finalTop a.label).image xs
    obtain ⟨C,ec,seen⟩ := finite_witness rec.1 E tops j
    have ac := ab.trans (be.trans ec)
    let f : Fin n ↪ Fin C.size := ⟨inclusion ac,(chart_fits rec.1 ac).1⟩
    have emb : a.Embeds C.chart f := (chart_fits rec.1 ac).embeds_of_labels (fun i => (label_inclusion ac i).symm)
    have full := high.trans (grade_mono rec.1 ec)
    have nm := nonminimal_persists rec.1 ab (be.trans ec) hn
    have map : indices C.point (Set.range A.point) = carrier f := by
      rw [indices_inclusion rec.1 ac,carrier,Finset.map_eq_image]; rfl
    have shared (i) (hi : i ∈ finalTop a.label) : j ≤ C.chart.tables.row (finalTop C.chart.label) (f i) := by
      have eq := seen (xs i) (Finset.mem_image_of_mem _ hi)
      have point : C.point (f i) = xs i := point_inclusion ac i
      rw [limit _ ((occ.2 i).trans (mem_finalTop.mp hi)),min_eq_right allowed,← point,C.local_point rec.1] at eq
      exact ENat.natCast_le_natCast.mp (min_eq_right_iff.mp eq)
    obtain ⟨G,hC,hD,hm⟩ := fit_over_context emb hd full (map ▸ nm) shared
    obtain ⟨ys,named,lab⟩ := rec.2 _ C.chart.base _ G hC.fits
      (by simpa only [carrier,Finset.map_eq_image,Fin.coe_castAddEmb] using hm)
      C.point C.occurs.1 (fun i => (C.occurs.2 i).trans (hC.label i))
    let zs := Fin.append C.point ys
    have tuple : zs ∘ donorInclusion f 1 = Fin.append xs ys := by
      funext i
      induction i using Fin.addCases with
      | left i => simp only [Function.comp_apply,donor_left,zs,Fin.append_left]; exact point_inclusion ac i
      | right i => simp [zs,donor_right]
    refine ⟨ys,tuple ▸ ((diagram_of_names rec.1 named).2 _ _ _).mpr hD.fits,?_⟩
    intro i
    rw [← tuple]; exact (lab _).trans (hD.label i).symm

theorem terminal_alternative (ξ : Ordinal.{0}) : TerminalAlternative ξ := by
  classical
  intro c l rec terminal
  let := c.val.toStructure
  by_cases seed : ∃ C : Context ξ l, Determines l (Set.range C.point) ξ
  · obtain ⟨C,det⟩ := seed
    exact ⟨.inl ⟨C.size,C.chart⟩,C.point,C.occurs,det⟩
  push Not at seed
  refine ⟨.inr (gradeBound ξ l),exact_of_limiting rec seed ?_⟩
  intro x top
  cases bound : gradeBound ξ l using ENat.recTopCoe with
  | coe K => exact limiting_of_bounded_grade rec.1 bound seed top
  | top =>
    by_contra unresolved
    exact terminal ⟨canonical ξ l,canonical_receives rec bound top unresolved⟩

end VCSimpler.Reading
