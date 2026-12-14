module

public import VCSimpler.Age

/-! # The three tests for a rooted one-point extension -/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

def Context.Minimal (C A : Context ξ l) : Prop :=
  C.chart.tables.MinimalOver (finalTop C.chart.label) (indices C.point (Set.range A.point))

theorem Context.minimal_factor (law : Lawful ξ l) {A B C : Context ξ l} (ab : A ≤ B) (bc : B ≤ C) :
    C.Minimal A ↔ C.Minimal B ∧ B.Minimal A := by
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
  unfold Minimal
  rw [eq,indices_inclusion law bc,indices_inclusion law ab]
  simpa only [Fixed,carrier,Finset.map_eq_image] using! (chart_embeds law bc).fixed_comp (e := f)

theorem Context.nonminimal_mono (law : Lawful ξ l) {A B C : Context ξ l} (ab : A ≤ B) (bc : B ≤ C)
    (nm : ¬ B.chart.tables.MinimalOver (finalTop B.chart.label) (indices B.point (Set.range A.point))) :
    ¬ C.chart.tables.MinimalOver (finalTop C.chart.label) (indices C.point (Set.range A.point)) := by
  exact fun h => nm ((minimal_factor law ab bc).mp h).2

/-- One bit at A handles every closed subroot of A at once. -/
theorem Context.determines_factor (law : Lawful ξ l) {P A : Context ξ l} (pa : P ≤ A) :
    Determines l (Set.range P.point) ξ ↔ Determines l (Set.range A.point) ξ ∧ A.Minimal P := by
  let := directed law
  refine ⟨fun det => ⟨?_,det _ A.chart A.point A.occurs pa⟩,?_⟩
  · intro n D xs occ sub
    exact (det n D xs occ (fun _ hi => sub (pa hi))).mono fun _ h => mem_indices.mpr (pa (mem_indices.mp h))
  rintro ⟨det,m⟩ n D xs occ sub
  let X : Context ξ l := ⟨n,D,xs,occ⟩
  obtain ⟨C,ac,xc⟩ := exists_ge_ge A X
  have cp := (minimal_factor law pa ac).mpr ⟨det _ C.chart C.point C.occurs ac,m⟩
  exact ((minimal_factor law (show P ≤ X from sub) xc).mp cp).2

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

/-- The test inside a finite cover. For a nonminimal request all three
conditions are read in the cover, with the root held fixed. -/
def Context.Allows (A C : Context ξ l) {k} (D : Chart (Fin (A.size+k)) ξ) : Prop :=
  D.Fixed (Fin.castAddEmb k) ∨
    D.topGrade ≤ C.topGrade ∧ Accepts D (C.localOffset ∘ A.point) ∧
    ¬ C.Minimal A

/-- Choose the cover *before* the subroot and the donor. All three finite observations
agree with those of the receiver at every grade through m. -/
theorem Context.window (A : Context ξ l) (law : Lawful ξ l) (m : ℕ) :
    ∃ B ≥ A, ∀ C ≥ B, ∀ P ≤ A, ∀ {k} (D : Chart (Fin (P.size+k)) ξ),
      P.chart.Embeds D (Fin.castAddEmb k) → D.topGrade ≤ m →
      (P.Allows C D ↔ D.Fixed (Fin.castAddEmb k) ∨
        ↑D.topGrade ≤ gradeBound ξ l ∧ Accepts D (limiting ξ l ∘ P.point) ∧
        ¬ Determines l (Set.range P.point) ξ) := by
  let := directed law
  have := nonempty_context law
  obtain ⟨Q,aq,cap⟩ := A.approximate law m
  obtain ⟨H,high⟩ := Tables.finite_cap_attained
    (fun (C : Context ξ l) (_ : Unit) => (C.topGrade : ℕ∞))
    (fun _ _ h _ => ENat.natCast_le_natCast.mpr (grade_mono law h)) {()} m
  obtain ⟨U,qu,hu⟩ := exists_ge_ge Q H
  have stabilize : ∃ B ≥ U, ∀ C ≥ B, (C.Minimal A ↔ Determines l (Set.range A.point) ξ) := by
    by_cases det : Determines l (Set.range A.point) ξ
    · exact ⟨U,le_rfl,fun C uc => iff_of_true
        (det _ C.chart C.point C.occurs (aq.trans (qu.trans uc))) det⟩
    obtain ⟨P,ap,nm⟩ := exists_nonminimal (C := A) det
    obtain ⟨B,ub,pb⟩ := exists_ge_ge U P
    exact ⟨B,ub,fun C bc => iff_of_false (nonminimal_mono law ap (pb.trans bc) nm) det⟩
  obtain ⟨B,ub,stable⟩ := stabilize
  refine ⟨B,aq.trans (qu.trans ub),?_⟩
  intro C bc P pa k D hd small
  have mc : (D.topGrade : ℕ∞) ≤ m := ENat.natCast_le_natCast.mpr small
  have grade : min (C.topGrade : ℕ∞) m = min (gradeBound ξ l) m :=
    high C (hu.trans (ub.trans bc)) () (by simp)
  have ge : D.topGrade ≤ C.topGrade ↔ (D.topGrade : ℕ∞) ≤ gradeBound ξ l := by
    simpa only [le_min_iff,and_iff_left mc,ENat.natCast_le_natCast,and_iff_left small] using
      (congrArg ((D.topGrade : ℕ∞) ≤ ·) grade).to_iff
  have eq : Accepts D (C.localOffset ∘ P.point) ↔ Accepts D (limiting ξ l ∘ P.point) := by
    apply exists_congr
    intro e
    apply and_congr_right
    intro _
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have top := mem_finalTop.mpr ((hd.label i).trans (mem_finalTop.mp hi))
    obtain ⟨z,hz⟩ := pa (Set.mem_range_self i)
    have hit := mem_finalTop.mpr ((A.occurs.2 z).symm.trans
      ((congrArg l hz).trans ((P.occurs.2 i).trans (mem_finalTop.mp top))))
    have h := cap C (qu.trans (ub.trans bc)) z hit
    simp only [Function.comp_apply,← hz]
    rw [← min_eq_right mc,← min_assoc,← min_assoc,h]
  rw [Allows,ge,eq,minimal_factor law pa (aq.trans (qu.trans (ub.trans bc))),
    determines_factor law pa,stable C bc]

/-- The same cover certifies all realized one-point requests of bounded
grade. A positive answer can always be realized outside the cover. -/
theorem Receiver.one_point_window (r : Receiver ξ l) (A : Context ξ l) (m : ℕ) :
    ∃ B ≥ A, ∀ C ≥ B, ∀ P ≤ A, ∀ D : Chart (Fin (P.size+1)) ξ,
      P.chart.Embeds D (Fin.castAddEmb 1) → D.topGrade ≤ m →
      ((∃ ys : Fin 1 → M, Occurs l D (Fin.append P.point ys)) → P.Allows C D) ∧
      (P.Allows C D → ∃ ys : Fin 1 → M, Occurs l D (Fin.append P.point ys) ∧
        ys 0 ∉ Set.range C.point) := by
  obtain ⟨B,ab,stable⟩ := A.window r.1 m
  refine ⟨B,ab,fun C bc P pa D hd hm =>
    ⟨fun occ => ?_,receive_fresh_at_cover r P C (pa.trans (ab.trans bc)) hd⟩⟩
  rw [stable C bc P pa D hd hm]
  obtain ⟨g,e,d⟩ := r.tests hd P.occurs occ
  exact or_iff_not_imp_left.mpr fun h => ⟨g,e,mt d h⟩

/-- Over a closed root, every realized one-point request can be realized
off any prescribed finite set, even if the original witness belongs to it. -/
theorem Receiver.fresh_one (r : Receiver ξ l) {n} {A : Chart (Fin n) ξ}
    {D : Chart (Fin (n+1)) ξ} (hd : A.Embeds D (Fin.castAddEmb 1)) {xs} (o : Occurs l A xs)
    (copy : ∃ ys : Fin 1 → M, Occurs l D (Fin.append xs ys)) (F : Finset M) :
    ∃ ys : Fin 1 → M, Occurs l D (Fin.append xs ys) ∧ ys 0 ∉ F := by
  let P : Context ξ l := ⟨_,A,xs,o⟩
  obtain ⟨B,_,test⟩ := r.one_point_window P D.topGrade
  obtain ⟨L,sub⟩ := exists_cover r.1 (Subtype.val : F → M)
  let := directed r.1
  obtain ⟨C,bc,lc⟩ := exists_ge_ge B L
  obtain ⟨yes,fresh⟩ := test C bc P le_rfl D hd le_rfl
  obtain ⟨ys,occ,out⟩ := fresh (yes copy)
  exact ⟨ys,occ,fun h => out (lc (sub ⟨⟨ys 0,h⟩,rfl⟩))⟩

/-- Once the grade, capped trace and determining-root test pass, fitting needs just one
finite cover. The cutoff can be the grade of the request. -/
theorem Receiver.occurs_one_iff (r : Receiver ξ l) {n} {A : Chart (Fin n) ξ}
    {D : Chart (Fin (n+1)) ξ} (hd : A.Embeds D (Fin.castAddEmb 1)) {xs} (o : Occurs l A xs) :
    (∃ ys : Fin 1 → M, Occurs l D (Fin.append xs ys)) ↔
      ↑D.topGrade ≤ gradeBound ξ l ∧ Accepts D (limiting ξ l ∘ xs) ∧
        (Determines l (Set.range xs) ξ → D.Fixed (Fin.castAddEmb 1)) := by
  refine ⟨r.tests hd o,?_⟩
  rintro ⟨g,e,d⟩
  let P : Context ξ l := ⟨_,A,xs,o⟩
  obtain ⟨B,pb,stable⟩ := P.window r.1 D.topGrade
  have ok : P.Allows B D := (stable B le_rfl P le_rfl D hd le_rfl).mpr
    (or_iff_not_imp_left.mpr fun h => ⟨g,e,mt d h⟩)
  exact (receive_fresh_at_cover r P B pb hd ok).imp fun _ h => h.1

end VCSimpler.Reading
