module

public import VCSimpler.SingleTest

/-! # Reading bounded extension lists by one-point questions

Above the grade of a root a uniform request tests numerical inequalities.
At the grade of a flat root it tests exactly the missing determination bit.
The bit can affect an otherwise possible request over a subroot only at this grade.
-/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context

universe u

variable {ξ : Ordinal.{0}} {n : ℕ}

/-- Choose the question before the occurrence of the root. Over a singleton of
smaller grade this simply tests whether its limiting offset reaches d. -/
theorem uniform_question (A : Chart (Fin n) ξ) (d : ℕ+) (h : A.topGrade ≤ d.val) :
    ∃ E : Chart (Fin (n+1)) ξ, A.Embeds E (Fin.castAddEmb 1) ∧ E.topGrade = d.val ∧
      ¬ E.Fixed (Fin.castAddEmb 1) ∧
      ∀ {M : Type u} [chartLanguage.Structure M] {l : M → Stamp} {xs : Fin n → M},
        Receiver ξ l → Occurs l A xs →
        ((∃ ys : Fin 1 → M, Occurs l E (Fin.append xs ys)) ↔
          ↑d.val ≤ gradeBound ξ l ∧ (∀ i ∈ finalTop A.label, ↑d.val ≤ limiting ξ l (xs i)) ∧
            ¬ Determines l (Set.range xs) ξ) := by
  obtain ⟨E,hd,_,grade,flat,nm⟩ := uniform_extension A d h
  refine ⟨E,hd,grade,nm,?_⟩
  intro M _ l xs r o
  rw [r.occurs_iff hd o, hd.accepts_iff]
  have row (i) (hi : i ∈ finalTop A.label) :
      E.tables.row (finalTop E.label) (Fin.castAdd 1 i) = E.topGrade :=
    flat _ (mem_finalTop.mpr ((hd.label i).symm.trans (mem_finalTop.mp hi)))
  simp [grade,nm,eq_comm (a := (d.val : ℕ∞))]
  intro _ _ cap i hi
  have val := cap i hi
  rw [row i (mem_finalTop.mpr hi),grade] at val
  exact val.le.trans (min_le_left _ _)

/-- Use the empty root to read the grade bound and singleton roots to
read the limiting offsets. Strict inequality rules out determination. -/
theorem above_question (A : Chart (Fin n) ξ) (d : ℕ+) (h : A.topGrade < d.val) :
    ∃ E : Chart (Fin (n+1)) ξ, A.Embeds E (Fin.castAddEmb 1) ∧ E.topGrade = d.val ∧
      ∀ {M : Type u} [chartLanguage.Structure M] {l : M → Stamp} {xs : Fin n → M},
        Receiver ξ l → Occurs l A xs →
        ((∃ ys : Fin 1 → M, Occurs l E (Fin.append xs ys)) ↔
          ↑d.val ≤ gradeBound ξ l ∧ ∀ i ∈ finalTop A.label, ↑d.val ≤ limiting ξ l (xs i)) := by
  obtain ⟨E,hd,grade,_,test⟩ := uniform_question.{u} A d h.le
  refine ⟨E,hd,grade,?_⟩
  intro M _ l xs r o
  rw [test r o]
  refine ⟨fun p => ⟨p.1,p.2.1⟩,fun p => ⟨p.1,p.2,fun det => ?_⟩⟩
  exact h.not_ge (ENat.natCast_le_natCast.mp
    (p.1.trans_eq (determining_grade r.1 ⟨n,A,xs,o⟩ det)))

/-- One question, common to all copies of a flat root, detects nondetermination. -/
theorem flat_question (A : Chart (Fin n) ξ) (h : A.Flat) (pos : 0 < A.topGrade) :
    ∃ E : Chart (Fin (n+1)) ξ, A.Embeds E (Fin.castAddEmb 1) ∧ E.topGrade = A.topGrade ∧
      ∀ {M : Type u} [chartLanguage.Structure M] {l : M → Stamp} {xs : Fin n → M},
        Receiver ξ l → Occurs l A xs →
        ((∃ ys : Fin 1 → M, Occurs l E (Fin.append xs ys)) ↔ ¬ Determines l (Set.range xs) ξ) := by
  obtain ⟨E,hd,grade,_,test⟩ := uniform_question.{u} A ⟨A.topGrade,pos⟩ le_rfl
  refine ⟨E,hd,grade,?_⟩
  intro M _ l xs r o
  let C : Context ξ l := ⟨n,A,xs,o⟩
  rw [test r o]
  refine ⟨fun p => p.2.2,fun nd => ⟨o.bound,fun i hi => ?_,nd⟩⟩
  apply le_trans _ (le_iSup (fun B : Context ξ l => B.localOffset (xs i)) C)
  change (A.topGrade : ℕ∞) ≤ C.localOffset (C.point i)
  rw [C.local_point r.1]
  exact le_of_eq (congrArg Nat.cast (h i hi).symm)

variable {M : Type*} [chartLanguage.Structure M] {l : M → Stamp}

/-- On a determining root the row never changes, even before capping. -/
theorem Context.limiting_fixed (law : Lawful ξ l) (P : Context ξ l)
    (det : Determines l (Set.range P.point) ξ) (i) (hi : i ∈ finalTop P.chart.label) :
    limiting ξ l (P.point i) = ↑(P.chart.tables.row (finalTop P.chart.label) i) := by
  let := directed law
  rw [← P.local_point law]
  refine le_antisymm (iSup_le fun C => ?_) (le_iSup (fun C : Context ξ l => C.localOffset _) P)
  obtain ⟨B,pb,cb⟩ := exists_ge_ge P C
  apply (offset_mono law cb _).trans_eq
  have e := chart_embeds law pb
  have m := det _ B.chart B.point B.occurs pb
  rw [indices_inclusion law pb] at m
  have f : B.chart.Fixed ⟨inclusion pb,(chart_fits law pb).1⟩ := by
    simpa only [Fixed,carrier,Finset.map_eq_image] using! m
  rw [P.local_point law,← point_inclusion pb i,B.local_point law]
  congr 1
  erw [(B.chart.legal.minimal ((e.closed _).mp P.chart.tables.univ_closed) f).2 _
    (e.trace_top ▸ Finset.mem_map_of_mem _ hi),e.trace_top,← e.row _ _ hi]

/-- If the numerical tests pass but determination prevents reception over P,
then every larger chart is flat of the same positive grade as the donor. -/
theorem Receiver.only_flat_veto (r : Receiver ξ l) {P A : Context ξ l} (pa : P ≤ A)
    {k} {D : Chart (Fin (P.size+k)) ξ} (hd : P.chart.Embeds D (Fin.castAddEmb k))
    (nm : ¬ D.Fixed (Fin.castAddEmb k)) (le : ↑D.topGrade ≤ gradeBound ξ l)
    (cap : Accepts D (limiting ξ l ∘ P.point)) (det : Determines l (Set.range P.point) ξ) :
    A.chart.Flat ∧ A.topGrade = D.topGrade ∧ 0 < D.topGrade := by
  have e := chart_embeds r.1 pa
  have fa := det _ A.chart A.point A.occurs pa
  rw [indices_inclusion r.1 pa] at fa
  have f : A.chart.Fixed ⟨inclusion pa,(chart_fits r.1 pa).1⟩ := by
    simpa only [Fixed,carrier,Finset.map_eq_image] using! fa
  have eq : P.chart.topGrade = D.topGrade := le_antisymm
    (by simpa only [atGrade_self] using hd.atGrade_le ξ)
    (ENat.natCast_le_natCast.mp (le.trans_eq (determining_grade r.1 P det)))
  refine ⟨(e.fixed_flat f).mp ?_,(e.fixed_grade f).symm.trans eq,positive_grade_of_free nm⟩
  intro i hi
  have u : D.tables.row (finalTop D.label) (Fin.castAdd k i) = D.topGrade :=
    D.legal.nonminimal ((hd.closed _).mp P.chart.tables.univ_closed) nm
      (by erw [hd.trace_top,← hd.grade_map]; exact eq) _
      (Finset.mem_inter.mpr ⟨mem_finalTop.mpr ((hd.label i).symm.trans (mem_finalTop.mp hi)),
        Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  have reach : (D.topGrade : ℕ∞) = min (limiting ξ l (P.point i)) ↑D.topGrade := by
    rcases (hd.accepts_iff _).mp cap with c|c
    · exact (congrArg Nat.cast u.symm).trans (c i hi)
    · exact c i hi
  rw [P.limiting_fixed r.1 det i hi] at reach
  exact le_antisymm (P.chart.tables.row_le_grade hi)
    (eq.le.trans (ENat.natCast_le_natCast.mp (reach.le.trans (min_le_left _ _))))

/-- The only information needed besides the two capped quantities is
one conditional bit at A. The test works at every subroot P of A. -/
theorem Receiver.bounded_list (r : Receiver ξ l) {P A : Context ξ l} (pa : P ≤ A)
    {k m : ℕ} {D : Chart (Fin (P.size+k)) ξ} (hd : P.chart.Embeds D (Fin.castAddEmb k))
    (small : D.topGrade ≤ m) :
    (∃ ys : Fin k → M, Occurs l D (Fin.append P.point ys)) ↔
      D.Fixed (Fin.castAddEmb k) ∨
        ↑D.topGrade ≤ gradeBound ξ l ∧ Accepts D (limiting ξ l ∘ P.point) ∧
        (A.Minimal P → A.chart.Flat → 0 < A.topGrade → A.topGrade ≤ m →
          ¬ Determines l (Set.range A.point) ξ) := by
  by_cases nm : D.Fixed (Fin.castAddEmb k)
  · exact iff_of_true (r.one.finite r.1 hd (fun _ => nm) le_top P.occurs) (.inl nm)
  rw [r.occurs_iff hd P.occurs,or_iff_right nm]
  refine and_congr_right fun grade => and_congr_right fun cap => ⟨?_,?_⟩
  · exact fun force f _ _ _ det =>
      nm (force ((determines_factor r.1 pa).mpr ⟨det,f⟩))
  intro bit det
  obtain ⟨flat,eq,pos⟩ := r.only_flat_veto pa hd nm grade cap det
  obtain ⟨da,f⟩ := (determines_factor r.1 pa).mp det
  exact (bit f flat (pos.trans_eq eq.symm) (eq.le.trans small) da).elim

end VCSimpler.Reading
