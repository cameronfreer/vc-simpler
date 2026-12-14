module

public import VCSimpler.CanonicalReceiver
public import VCSimpler.FitDonor
public import VCSimpler.KnightDepth
public import VCSimpler.Determining

/-! # Every terminal receiver has a determining root or is generic within its grade bound -/

@[expose] public section

namespace VCSimpler.Reading

open Coding Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

namespace Context

/-- With no determining root a terminal receiver has arbitrarily good
simultaneous witnesses on each finite root, up to its grade bound. -/
theorem supporting_cover (rec : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ))
    (noSeed : ∀ C : Context ξ l, ¬ Determines l (Set.range C.point) ξ)
    (A : Context ξ l) {j : ℕ} (allowed : ↑j ≤ gradeBound ξ l) :
    ∃ C ≥ A, j ≤ C.topGrade ∧
      ¬ C.chart.tables.MinimalOver (finalTop C.chart.label) (indices C.point (Set.range A.point)) ∧
      ∀ i ∈ finalTop A.chart.label, ↑j ≤ C.localOffset (A.point i) := by
  cases bound : gradeBound ξ l using ENat.recTopCoe with
  | top =>
    -- No finite limiting offset is possible. Realize the cutoff j simultaneously.
    obtain ⟨B,ab,cap⟩ := A.approximate rec.1 j
    obtain ⟨C,bc,high⟩ := B.higher rec.1 bound (max j A.topGrade)
    refine ⟨C,ab.trans bc,(le_max_left ..).trans high.le,?_,fun i hi => ?_⟩
    · rw [indices_inclusion rec.1 (ab.trans bc)]
      intro m
      apply ((le_max_right ..).trans_lt high).ne
      apply (chart_embeds rec.1 (ab.trans bc)).fixed_grade
      simpa only [Chart.Fixed,carrier,Finset.map_eq_image] using! m
    · have lim : limiting ξ l (A.point i) = ⊤ := by
        by_contra finite
        exact terminal ⟨_,canonical_receives rec bound ((A.occurs.2 i).trans (mem_finalTop.mp hi)) finite⟩
      exact (le_min (lim ▸ le_top : ↑j ≤ limiting ξ l (A.point i)) le_rfl).trans
        ((cap C bc i hi).ge.trans (min_le_left ..))
  | coe K =>
    -- A nonminimal step at maximum grade forces the uniform row on the entire trace.
    obtain ⟨B,ab,hb⟩ := exists_full_grade rec.1 A bound
    obtain ⟨C,bc,nm⟩ := exists_nonminimal (noSeed B)
    have eq := le_antisymm (grade_mono rec.1 bc)
      ((ENat.natCast_le_natCast.mp (C.grade_le_bound.trans_eq bound)).trans_eq hb.symm)
    have full := (ENat.natCast_le_natCast.mp (allowed.trans_eq bound)).trans_eq (hb.symm.trans eq)
    refine ⟨C,ab.trans bc,full,?_,fun i hi => ?_⟩
    · intro m
      exact nm (m.mono fun _ h => mem_indices.mpr (ab (mem_indices.mp h)))
    · have fits := chart_fits rec.1 bc
      have grade := (chart_embeds rec.1 bc).grade_map (finalTop B.chart.label)
      rw [Finset.map_eq_image] at grade
      change B.topGrade = C.chart.tables.grade ((finalTop B.chart.label).image (inclusion bc)) at grade
      rw [top_trace rec.1] at grade
      have row := C.chart.legal.nonminimal ((fits.2.1 _).mp B.chart.tables.univ_closed)
        (indices_inclusion rec.1 bc ▸ nm) (grade.symm.trans eq)
      obtain ⟨k,hk⟩ := ab (Set.mem_range_self (f := A.point) i)
      have top := mem_finalTop.mpr ((B.occurs.2 k).symm.trans
        ((congrArg l hk).trans ((A.occurs.2 i).trans (mem_finalTop.mp hi))))
      rw [← hk,← point_inclusion bc k,C.local_point rec.1,
        row _ (top_trace rec.1 bc ▸ Finset.mem_image_of_mem _ top)]
      exact ENat.natCast_le_natCast.mpr full

end Context

/-- A single strip supplies a copy of the requested point outside the entire cover. -/
theorem receive_fresh_at_cover (rec : Receiver ξ l) (A C : Context ξ l) (ac : A ≤ C)
    {D : Chart (Fin (A.size+1)) ξ} (hd : A.chart.Embeds D (Fin.castAddEmb 1))
    (ready : D.Fixed (Fin.castAddEmb 1) ∨
      D.topGrade ≤ C.topGrade ∧ Accepts D (C.localOffset ∘ A.point) ∧
      ¬ C.chart.tables.MinimalOver (finalTop C.chart.label) (indices C.point (Set.range A.point))) :
    ∃ ys : Fin 1 → M, Occurs l D (Fin.append A.point ys) ∧ ys 0 ∉ Set.range C.point := by
  let f : Fin A.size ↪ Fin C.size := ⟨inclusion ac,(chart_fits rec.1 ac).1⟩
  have emb := chart_embeds rec.1 ac
  have support : ∃ G : Chart (Fin (C.size+1)) ξ, C.chart.Embeds G (Fin.castAddEmb 1) ∧
      D.Embeds G (donorInclusion f 1) ∧ G.Fixed (Fin.castAddEmb 1) := by
    rcases ready with fixed | ⟨full,cap,nm⟩
    · obtain ⟨G,s⟩ := strip emb hd False
      exact ⟨G,s.left,s.right,s.left_min (.inl fixed)⟩
    rw [indices_inclusion rec.1 ac] at nm
    apply fit_with_cap emb hd full (by simpa only [carrier,Finset.map_eq_image] using! nm)
    obtain ⟨e,he,agree⟩ := cap
    refine ⟨e,he,fun i hi => ?_⟩
    have eq := agree i hi
    rw [Function.comp_apply,← point_inclusion ac i,C.local_point rec.1] at eq
    exact eq
  obtain ⟨G,hC,hD,hm⟩ := support
  obtain ⟨ys,named,lab⟩ := rec.2 _ C.chart.base _ G hC.fits
    (by simpa only [Fixed,carrier,Finset.map_eq_image,Fin.coe_castAddEmb] using hm)
    C.point C.occurs.1 (fun i => (C.occurs.2 i).trans (hC.label i))
  have tuple : Fin.append C.point ys ∘ donorInclusion f 1 = Fin.append A.point ys := by
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Function.comp_apply,donor_left,Fin.append_left]; exact point_inclusion ac i
    | right i => simp [donor_right]
  refine ⟨ys,tuple ▸ (show Occurs l G _ from ⟨named,lab⟩).pull rec.1 hD,?_⟩
  rintro ⟨i,hi⟩
  exact (Fin.append_injective_iff.mp (diagram_of_names rec.1 named).1).2.2 i 0 hi

theorem receive_at_cover (rec : Receiver ξ l) (A C : Context ξ l) (ac : A ≤ C)
    {D : Chart (Fin (A.size+1)) ξ} (hd : A.chart.Embeds D (Fin.castAddEmb 1))
    (full : D.topGrade ≤ C.topGrade)
    (nm : ¬ C.chart.tables.MinimalOver (finalTop C.chart.label) (indices C.point (Set.range A.point)))
    (cap : Accepts D (C.localOffset ∘ A.point)) :
    ∃ ys : Fin 1 → M, Occurs l D (Fin.append A.point ys) := by
  obtain ⟨ys,o,_⟩ := receive_fresh_at_cover rec A C ac hd (.inr ⟨full,cap,nm⟩)
  exact ⟨ys,o⟩

theorem terminal_exact (rec : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ))
    (noSeed : ∀ C : Context ξ l, ¬ Determines l (Set.range C.point) ξ) :
    ExactAbove l ∅ (boundedClass ξ (gradeBound ξ l)) := by
  suffices p : OnePoint ξ l False (gradeBound ξ l) by
    intro n a xs occ _ k D fit labels
    exact ⟨fun ⟨ys,h⟩ => (⟨_,D,Fin.append xs ys,h⟩ : Context ξ l).grade_le_bound,
      fun allowed => p.finite rec.1 (fit.embeds_of_labels labels) False.elim allowed occ⟩
  intro n a D hd _ allowed xs occ
  let A : Context ξ l := ⟨_,a,xs,occ⟩
  obtain ⟨C,ac,full,nm,high⟩ := supporting_cover rec terminal noSeed A allowed
  suffices cap : Accepts D (C.localOffset ∘ xs) from
    (receive_fresh_at_cover rec A C ac hd (.inr ⟨full,cap,nm⟩)).imp fun _ h => h.1
  refine ⟨_,.inr (fun _ _ => rfl),fun i hi => (min_eq_right ?_).symm⟩
  exact high i (mem_finalTop.mpr ((hd.label i).trans (mem_finalTop.mp hi)))

abbrev Key (ξ : Ordinal.{0}) := (Σ n : ℕ, Chart (Fin n) ξ) ⊕ ℕ∞

def HasKey {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} (l : M → Stamp) : Key ξ → Prop
  | .inl ⟨_,C⟩ => ∃ xs, Occurs l C xs ∧ Determines l (Set.range xs) ξ
  | .inr K => ExactAbove l ∅ (boundedClass ξ K)

theorem terminal_key (rec : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ)) :
    ∃ s : Key ξ, HasKey l s := by
  classical
  by_cases seed : ∃ C : Context ξ l, Determines l (Set.range C.point) ξ
  · obtain ⟨C,det⟩ := seed
    exact ⟨.inl ⟨C.size,C.chart⟩,C.point,C.occurs,det⟩
  push Not at seed
  exact ⟨.inr (gradeBound ξ l),terminal_exact rec terminal seed⟩

end VCSimpler.Reading
