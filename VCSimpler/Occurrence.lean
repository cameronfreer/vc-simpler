module

public import VCSimpler.Age

/-! # The three tests for a rooted one-point extension -/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

theorem Context.nonminimal_mono (law : Lawful ξ l) {A B C : Context ξ l} (ab : A ≤ B) (bc : B ≤ C)
    (nm : ¬ B.chart.tables.MinimalOver (finalTop B.chart.label) (indices B.point (Set.range A.point))) :
    ¬ C.chart.tables.MinimalOver (finalTop C.chart.label) (indices C.point (Set.range A.point)) := by
  let f : Fin A.size ↪ Fin B.size := ⟨inclusion ab,(chart_fits law ab).1⟩
  let g : Fin B.size ↪ Fin C.size := ⟨inclusion bc,(chart_fits law bc).1⟩
  have eq : indices C.point (Set.range A.point) = carrier (f.trans g) := by
    rw [indices_inclusion law (ab.trans bc),carrier,Finset.map_eq_image]
    have same : inclusion (ab.trans bc) = ⇑(f.trans g) := by
      funext i
      apply C.injective law
      exact (point_inclusion _ i).trans ((point_inclusion bc (inclusion ab i)).trans
        (point_inclusion ab i)).symm
    rw [same]
  rw [eq]
  intro fixed
  apply nm
  rw [indices_inclusion law ab]
  simpa only [Fixed,carrier,Finset.map_eq_image] using! ((chart_embeds law bc).fixed_comp (e := f)).mp fixed |>.2

section
variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {a k : ℕ} {A : Chart (Fin a) ξ} {D : Chart (Fin (a+k)) ξ} {xs : Fin a → M}

theorem Receiver.tests (r : Receiver ξ l) (hd : A.Embeds D (Fin.castAddEmb k)) (o : Occurs l A xs)
    (copy : ∃ ys : Fin k → M, Occurs l D (Fin.append xs ys)) :
    ↑D.topGrade ≤ gradeBound ξ l ∧ Accepts D (limiting ξ l ∘ xs) ∧
      (Determines l (Set.range xs) ξ → D.Fixed (Fin.castAddEmb k)) := by
  obtain ⟨ys,occ⟩ := copy
  let C : Context ξ l := ⟨_,D,_,occ⟩
  refine ⟨occ.bound,⟨_,(C.limiting_lawful r.1).cap,fun i _ => ?_⟩,fun det => ?_⟩
  · simp [C,Chart.topGrade]
  · have m := (exact_above_determining r det _ A xs o (Set.Subset.refl _) k D hd.fits hd.label).mp ⟨ys,occ⟩
    simpa only [minimalClass,Fixed,carrier,Finset.map_eq_image,Fin.coe_castAddEmb] using m

end

/-- Once the grade, capped trace and determining-root test pass, fitting needs just one
finite cover. The age supplies a grade witness without any assumption on the bound. -/
theorem Receiver.occurs_one_iff (r : Receiver ξ l) {n} {A : Chart (Fin n) ξ}
    {D : Chart (Fin (n+1)) ξ} (hd : A.Embeds D (Fin.castAddEmb 1)) {xs} (o : Occurs l A xs) :
    (∃ ys : Fin 1 → M, Occurs l D (Fin.append xs ys)) ↔
      ↑D.topGrade ≤ gradeBound ξ l ∧ Accepts D (limiting ξ l ∘ xs) ∧
        (Determines l (Set.range xs) ξ → D.Fixed (Fin.castAddEmb 1)) := by
  refine ⟨r.tests hd o,?_⟩
  rintro ⟨le,⟨e,perm,agree⟩,cond⟩
  by_cases fixed : D.Fixed (Fin.castAddEmb 1)
  · exact r.one _ _ D hd (fun _ => fixed) le_top _ o
  let P : Context ξ l := ⟨_,A,xs,o⟩
  obtain ⟨B,pb,nm⟩ := exists_nonminimal (C := P) (mt cond fixed)
  obtain ⟨Q,pq,cap⟩ := P.approximate r.1 D.topGrade
  obtain ⟨zs,other⟩ := (r.age D).mpr le
  let H : Context ξ l := ⟨_,D,zs,other⟩
  let := directed r.1
  obtain ⟨U,bu,qu⟩ := exists_ge_ge B Q
  obtain ⟨C,uc,hc⟩ := exists_ge_ge U H
  have bc := bu.trans uc
  apply receive_at_cover r P C (pb.trans bc) hd (grade_mono r.1 hc) (nonminimal_mono r.1 pb bc nm)
  refine ⟨e,perm,fun i hi => ?_⟩
  have top := mem_finalTop.mpr ((hd.label i).trans (mem_finalTop.mp hi))
  exact (agree i hi).trans (cap C (qu.trans uc) i top).symm

end VCSimpler.Reading
