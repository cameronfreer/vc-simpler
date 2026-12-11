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

def Fixed (B A : Context ξ l) :=
  B.chart.tables.MinimalOver (finalTop B.chart.label) (indices B.point (Set.range A.point))

def ForcesLow (A : Context ξ l) (j : ℕ) :=
  ∀ C ≥ A, j ≤ C.topGrade → ¬ C.Fixed A →
    ∃ x ∈ Set.range A.point, l x = none ∧ C.localOffset x < j

theorem omitted (rec : Receiver ξ l) {A : Context ξ l} {D : Chart (Fin (A.size+1)) ξ}
    (hd : A.chart.Embeds D (Fin.castAddEmb 1))
    (miss : ¬ ∃ ys : Fin 1 → M, Occurs l D (Fin.append A.point ys)) : A.ForcesLow D.topGrade := by
  intro C ac full nm
  let f : Fin A.size ↪ Fin C.size := ⟨inclusion ac,(chart_fits rec.1 ac).1⟩
  have emb : A.chart.Embeds C.chart f := (chart_fits rec.1 ac).embeds_of_labels
    (fun i => (label_inclusion ac i).symm)
  have map : indices C.point (Set.range A.point) = carrier f := by
    rw [indices_inclusion rec.1 ac,carrier,Finset.map_eq_image]; rfl
  by_contra! high
  have shared (i) (hi : i ∈ finalTop A.chart.label) :
      D.topGrade ≤ C.chart.tables.row (finalTop C.chart.label) (f i) := by
    have ge := high (A.point i) (Set.mem_range_self i) ((A.occurs.2 i).trans (mem_finalTop.mp hi))
    rw [← point_inclusion ac i,C.local_point rec.1] at ge
    exact ENat.natCast_le_natCast.mp ge
  unfold Fixed at nm
  obtain ⟨G,hC,hD,hm⟩ := fit_over_context emb hd full (map ▸ nm) shared
  obtain ⟨ys,named,lab⟩ := rec.2 _ C.chart.base _ G hC.fits
    (by simpa only [carrier,Finset.map_eq_image,Fin.coe_castAddEmb] using hm)
    C.point C.occurs.1 (fun i => (C.occurs.2 i).trans (hC.label i))
  have tuple : Fin.append C.point ys ∘ donorInclusion f 1 = Fin.append A.point ys := by
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Function.comp_apply,donor_left,Fin.append_left]; exact point_inclusion ac i
    | right i => simp [donor_right]
  exact miss ⟨ys,tuple ▸ (show Occurs l G _ from ⟨named,lab⟩).pull rec.1 hD⟩

theorem fixed_grade (law : Lawful ξ l) {A B : Context ξ l} (ab : A ≤ B) (h : B.Fixed A) :
    A.topGrade = B.topGrade := by
  unfold Fixed at h
  rw [indices_inclusion law ab] at h
  have fits := chart_fits law ab
  unfold topGrade
  rw [← fits.grade,top_trace]
  exact (B.chart.legal.minimal ((fits.2.1 _).mp A.chart.tables.univ_closed) h).1

/-- One missed point forces equality of entire capped rows. At equal grades
it also forces minimality, so the finite and infinite cases share this step. -/
theorem ForcesLow.coherence (law : Lawful ξ l) {A C B : Context ξ l} {j}
    (om : A.ForcesLow j) (ac : A ≤ C) (cb : C ≤ B) (large : j ≤ C.topGrade) :
    (B.Fixed C ↔ C.topGrade = B.topGrade) ∧
    ∀ i ∈ finalTop C.chart.label, min (B.localOffset (C.point i)) (C.topGrade : ℕ∞) =
      C.chart.tables.row (finalTop C.chart.label) i := by
  have fits := chart_fits law cb
  have cl := (fits.2.1 _).mp C.chart.tables.univ_closed
  by_cases m : B.Fixed C
  · have grade := fixed_grade law cb m
    refine ⟨iff_of_true m grade,fun i hi => ?_⟩
    unfold Fixed at m
    rw [indices_inclusion law cb] at m
    have eq := (B.chart.legal.minimal cl m).2 _ (top_trace cb ▸ Finset.mem_image_of_mem _ hi)
    rw [← point_inclusion cb i,B.local_point law,eq,← top_trace,← fits.2.2.2 _ _ hi]
    exact min_eq_left (ENat.natCast_le_natCast.mpr (C.chart.tables.row_le_grade hi))
  have nm : ¬ B.Fixed A := by
    intro h
    apply m
    have sub : indices B.point (Set.range A.point) ⊆ indices B.point (Set.range C.point) :=
      fun _ hi => mem_indices.mpr (ac (mem_indices.mp hi))
    exact fun W hw he => h _ hw (by
      simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr sub] using congrArg (· ∩ indices B.point (Set.range A.point)) he)
  obtain ⟨x,hx,top,low⟩ := om B (ac.trans cb) (large.trans (grade_mono law cb)) nm
  obtain ⟨i,rfl⟩ := ac hx
  have hi := mem_finalTop.mpr ((C.occurs.2 i).symm.trans top)
  refine ⟨iff_of_false m ?_, C.chart.tables.low_forces_row (restrict_offset law cb) hi
    (low.trans_le (ENat.natCast_le_natCast.mpr large))⟩
  intro eq
  unfold Fixed at m
  rw [indices_inclusion law cb] at m
  have grade := fits.grade (finalTop C.chart.label)
  rw [top_trace] at grade
  have row := B.chart.legal.nonminimal cl m (grade.trans eq) _
    (top_trace cb ▸ Finset.mem_image_of_mem _ hi)
  rw [← point_inclusion cb i,B.local_point law,row] at low
  exact low.not_ge (ENat.natCast_le_natCast.mpr (large.trans_eq eq))

theorem ForcesLow.resolves (law : Lawful ξ l) {A : Context ξ l} {j}
    (om : A.ForcesLow j) (bound : gradeBound ξ l = ⊤) :
    ∃ x, l x = none ∧ limiting ξ l x ≠ ⊤ := by
  obtain ⟨C,ac,lc⟩ := grade_witness law A (j := max j A.topGrade + 1) (by rw [bound]; exact le_top)
  have high := (le_max_left ..).trans (Nat.le_of_succ_le lc)
  obtain ⟨x,hx,top,low⟩ := om C ac high (fun m =>
    ((le_max_right ..).trans_lt (Nat.lt_of_succ_le lc)).ne (fixed_grade law ac m))
  obtain ⟨i,rfl⟩ := ac hx
  have hi := mem_finalTop.mpr ((C.occurs.2 i).symm.trans top)
  refine ⟨_,top,ne_of_lt (lt_of_le_of_lt (iSup_le fun B => ?_) (ENat.natCast_lt_top j))⟩
  have := directed law
  obtain ⟨E,ce,be⟩ := exists_ge_ge C B
  have eq := (om.coherence law ac ce high).2 i hi
  rw [← C.local_point law] at eq
  exact (offset_mono law be _).trans (le_of_lt ((min_lt_iff.mp (eq.trans_lt low)).resolve_right
    (not_lt.mpr (ENat.natCast_le_natCast.mpr high))))

end Context

theorem terminal_exact (rec : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ))
    (noSeed : ∀ C : Context ξ l, ¬ Determines l (Set.range C.point) ξ) :
    ExactAbove l ∅ (boundedClass ξ (gradeBound ξ l)) := by
  suffices p : OnePoint ξ l False (gradeBound ξ l) by
    intro n a xs occ _ k D fit labels
    exact ⟨fun ⟨ys,h⟩ => (⟨_,D,Fin.append xs ys,h⟩ : Context ξ l).grade_le_bound,
      fun allowed => p.finite rec.1 (fit.embeds_of_labels labels) False.elim allowed occ⟩
  intro n a D hd _ allowed xs occ
  let A : Context ξ l := ⟨_,a,xs,occ⟩
  by_contra miss
  have om := omitted rec (A := A) (D := D) hd miss
  cases bound : gradeBound ξ l using ENat.recTopCoe with
  | coe K =>
    obtain ⟨C,ac,hc⟩ := exists_full_grade rec.1 A bound
    obtain ⟨B,cb,nm⟩ := exists_nonminimal (noSeed C)
    have large := (ENat.natCast_le_natCast.mp (allowed.trans_eq bound)).trans_eq hc.symm
    exact nm ((om.coherence rec.1 ac cb large).1.mpr (le_antisymm (grade_mono rec.1 cb)
      ((ENat.natCast_le_natCast.mp (B.grade_le_bound.trans_eq bound)).trans_eq hc.symm)))
  | top =>
    obtain ⟨_,ht,finite⟩ := om.resolves rec.1 bound
    exact terminal ⟨_,canonical_receives rec bound ht finite⟩

theorem terminal_alternative (ξ : Ordinal.{0}) : TerminalAlternative ξ := by
  classical
  intro c l rec terminal
  let := c.val.toStructure
  by_cases seed : ∃ C : Context ξ l, Determines l (Set.range C.point) ξ
  · obtain ⟨C,det⟩ := seed
    exact ⟨.inl ⟨C.size,C.chart⟩,C.point,C.occurs,det⟩
  push Not at seed
  exact ⟨.inr (gradeBound ξ l),terminal_exact rec terminal seed⟩

end VCSimpler.Reading
