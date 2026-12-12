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

/-- With no determining root a terminal receiver has arbitrarily good
simultaneous witnesses on each finite root, up to its grade bound. -/
theorem supporting_cover (rec : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ))
    (noSeed : ∀ C : Context ξ l, ¬ Determines l (Set.range C.point) ξ)
    (A : Context ξ l) {j : ℕ} (allowed : ↑j ≤ gradeBound ξ l) :
    ∃ C ≥ A, j ≤ C.topGrade ∧
      ¬ C.chart.tables.MinimalOver (finalTop C.chart.label) (indices C.point (Set.range A.point)) ∧
      ∀ i ∈ finalTop A.chart.label, ↑j ≤ C.localOffset (A.point i) := by
  let := directed rec.1
  cases bound : gradeBound ξ l using ENat.recTopCoe with
  | top =>
    -- No finite limiting offset is possible. Realize the cutoff j simultaneously.
    have := nonempty_context rec.1
    obtain ⟨F,cap⟩ := Tables.finite_cap_attained (fun S i => S.localOffset (A.point i))
      (fun _ _ le i => offset_mono rec.1 le (A.point i)) (finalTop A.chart.label) j
    obtain ⟨Z,hz⟩ := iSup_eq_top.mp bound (↑(max j A.topGrade)) (ENat.natCast_lt_top _)
    obtain ⟨B,ab,fb⟩ := exists_ge_ge A F
    obtain ⟨C,bc,zc⟩ := exists_ge_ge B Z
    have high := (ENat.natCast_lt_natCast.mp hz).trans_le (grade_mono rec.1 zc)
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
        ((cap C (fb.trans bc) i hi).ge.trans (min_le_left ..))
  | coe K =>
    -- A nonminimal step at maximum grade forces the uniform row on the entire trace.
    obtain ⟨B,ab,hb⟩ := exists_full_grade rec.1 A bound
    obtain ⟨C,bc,nm⟩ := exists_nonminimal (noSeed B)
    have eq := le_antisymm (grade_mono rec.1 bc)
      ((ENat.natCast_le_natCast.mp (C.grade_le_bound.trans_eq bound)).trans_eq hb.symm)
    have full := (ENat.natCast_le_natCast.mp (allowed.trans_eq bound)).trans_eq (hb.symm.trans eq)
    refine ⟨C,ab.trans bc,full,?_,fun i hi => ?_⟩
    · intro m
      have sub : indices C.point (Set.range A.point) ⊆ indices C.point (Set.range B.point) :=
        fun _ h => mem_indices.mpr (ab (mem_indices.mp h))
      exact nm fun W hw he => m _ hw (by
        simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr sub] using
          congrArg (· ∩ indices C.point (Set.range A.point)) he)
    · have fits := chart_fits rec.1 bc
      have grade := fits.grade (finalTop B.chart.label)
      rw [top_trace rec.1] at grade
      have row := C.chart.legal.nonminimal ((fits.2.1 _).mp B.chart.tables.univ_closed)
        (indices_inclusion rec.1 bc ▸ nm) (grade.trans eq)
      obtain ⟨k,hk⟩ := ab (Set.mem_range_self (f := A.point) i)
      have top := mem_finalTop.mpr ((B.occurs.2 k).symm.trans
        ((congrArg l hk).trans ((A.occurs.2 i).trans (mem_finalTop.mp hi))))
      rw [← hk,← point_inclusion bc k,C.local_point rec.1,
        row _ (top_trace rec.1 bc ▸ Finset.mem_image_of_mem _ top)]
      exact ENat.natCast_le_natCast.mpr full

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
  obtain ⟨C,ac,full,nm,high⟩ := supporting_cover rec terminal noSeed A allowed
  let f : Fin A.size ↪ Fin C.size := ⟨inclusion ac,(chart_fits rec.1 ac).1⟩
  have emb := chart_embeds rec.1 ac
  have map : indices C.point (Set.range A.point) = carrier f := by
    rw [indices_inclusion rec.1 ac,carrier,Finset.map_eq_image]; rfl
  have shared (i) (hi : i ∈ finalTop A.chart.label) :
      D.topGrade ≤ C.chart.tables.row (finalTop C.chart.label) (f i) := by
    have ge := high i hi
    rw [← point_inclusion ac i,C.local_point rec.1] at ge
    exact ENat.natCast_le_natCast.mp ge
  obtain ⟨G,hC,hD,hm⟩ := fit_over_context emb hd full (map ▸ nm) shared
  obtain ⟨ys,named,lab⟩ := rec.2 _ C.chart.base _ G hC.fits
    (by simpa only [carrier,Finset.map_eq_image,Fin.coe_castAddEmb] using hm)
    C.point C.occurs.1 (fun i => (C.occurs.2 i).trans (hC.label i))
  have tuple : Fin.append C.point ys ∘ donorInclusion f 1 = Fin.append A.point ys := by
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Function.comp_apply,donor_left,Fin.append_left]; exact point_inclusion ac i
    | right i => simp [donor_right]
  exact ⟨ys,tuple ▸ (show Occurs l G _ from ⟨named,lab⟩).pull rec.1 hD⟩

theorem terminal_key (rec : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ)) :
    ∃ s : Key ξ, HasKey l s := by
  classical
  by_cases seed : ∃ C : Context ξ l, Determines l (Set.range C.point) ξ
  · obtain ⟨C,det⟩ := seed
    exact ⟨.inl ⟨C.size,C.chart⟩,C.point,C.occurs,det⟩
  push Not at seed
  exact ⟨.inr (gradeBound ξ l),terminal_exact rec terminal seed⟩

theorem terminal_alternative (ξ : Ordinal.{0}) : TerminalAlternative ξ :=
  fun c _ rec terminal => @terminal_key ℕ c.val.toStructure ξ _ rec terminal

end VCSimpler.Reading
