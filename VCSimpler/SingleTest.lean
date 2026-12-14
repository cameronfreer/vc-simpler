module

public import VCSimpler.Occurrence

/-! # Replacing a nonminimal finite request by one point

Install the donor's grade and its trace on a one-point extension.
A single strip then makes the original donor available over that point.
-/

@[expose] public section

namespace VCSimpler.Chart

variable {a k : ℕ} {ξ : Ordinal.{0}} {A : Chart (Fin a) ξ}
  {D : Chart (Fin (a+k)) ξ} {P : Chart (Fin (a+1)) ξ}

/-- Two donors have the same numerical tests on the specified root. -/
def SameTrace (A : Chart (Fin a) ξ) (D : Chart (Fin (a+k)) ξ) (P : Chart (Fin (a+1)) ξ) :=
  P.topGrade = D.topGrade ∧ ∀ i ∈ finalTop A.label,
    P.tables.row (finalTop P.label) (Fin.castAdd 1 i) =
    D.tables.row (finalTop D.label) (Fin.castAdd k i)

theorem Embeds.accepts_iff {b : ℕ} {E : Chart (Fin (a+b)) ξ} (h : A.Embeds E (Fin.castAddEmb b)) (r : Fin a → ℕ∞) :
    Accepts E r ↔
      (∀ i ∈ finalTop A.label, ↑(E.tables.row (finalTop E.label) (Fin.castAdd b i)) =
        min (r i) (E.topGrade : ℕ∞)) ∨
      (∀ i ∈ finalTop A.label, ↑E.topGrade = min (r i) (E.topGrade : ℕ∞)) := by
  have trace i : Fin.castAdd b i ∈ finalTop E.label ↔ i ∈ finalTop A.label := by
    rw [mem_finalTop,mem_finalTop,h.label]; rfl
  constructor
  · rintro ⟨e,he,cap⟩
    exact he.imp (fun f i hi => (f _ ((trace i).mpr hi)).symm.trans (cap i ((trace i).mpr hi)))
      (fun f i hi => (f _ ((trace i).mpr hi)).symm.trans (cap i ((trace i).mpr hi)))
  · rintro (u|u)
    · exact ⟨_,.inl (fun _ _ => rfl),fun i hi => u i ((trace i).mp hi)⟩
    · exact ⟨_,.inr (fun _ _ => rfl),fun i hi => u i ((trace i).mp hi)⟩

theorem SameTrace.accepts (s : SameTrace A D P)
    (hd : A.Embeds D (Fin.castAddEmb k)) (hp : A.Embeds P (Fin.castAddEmb 1)) (r : Fin a → ℕ∞) :
    Accepts D r ↔ Accepts P r := by
  rw [hd.accepts_iff,hp.accepts_iff,s.1]
  exact or_congr (forall_congr' fun i => forall_congr' fun hi => by rw [s.2 i hi]) Iff.rfl

theorem positive_grade_of_free (nm : ¬ D.Fixed (Fin.castAddEmb k)) :
    0 < D.topGrade := Nat.pos_of_ne_zero fun h => nm (by
    intro W hw _
    rw [(D.tables.grade_eq_zero_iff).mp h] at hw ⊢
    exact Finset.subset_empty.mp (Tables.subset_of_thin D.legal hw))

/-- For a nonminimal donor, one fresh top can stand in for the entire request. -/
theorem one_point_test (hd : A.Embeds D (Fin.castAddEmb k)) (nm : ¬ D.Fixed (Fin.castAddEmb k)) :
    ∃ P : Chart (Fin (a+1)) ξ, A.Embeds P (Fin.castAddEmb 1) ∧
      ¬ P.Fixed (Fin.castAddEmb 1) ∧ SameTrace A D P ∧
      ∃ G : Chart (Fin ((a+k)+1)) ξ, D.Embeds G (Fin.castAddEmb 1) ∧
        P.Embeds G (donorInclusion (Fin.castAddEmb k) 1) ∧
        G.Fixed (donorInclusion (Fin.castAddEmb k) 1) := by
  classical
  have pos := positive_grade_of_free nm
  let j : ℕ+ := ⟨D.topGrade,pos⟩
  have le : A.topGrade ≤ D.topGrade := by simpa only [atGrade_self] using hd.atGrade_le ξ
  by_cases flat : ∀ i ∈ finalTop A.label,
      D.tables.row (finalTop D.label) (Fin.castAdd k i) = D.topGrade
  · obtain ⟨P,hp,_,grade,uniform,free⟩ := uniform_extension A j le
    obtain ⟨G,s⟩ := strip hd hp False
    refine ⟨P,hp,free,⟨grade,fun i hi => ?_⟩,G,s.left,s.right,
      s.right_min (.inr ⟨grade.ge,free,uniform⟩)⟩
    exact (uniform _ (mem_finalTop.mpr ((hp.label i).symm.trans (mem_finalTop.mp hi)))).trans
      (grade.trans (flat i hi).symm)
  push Not at flat
  obtain ⟨x,hx,ne⟩ := flat
  have ix : Fin.castAdd k x ∈ finalTop D.label :=
    mem_finalTop.mpr ((hd.label x).symm.trans (mem_finalTop.mp hx))
  have strict : A.topGrade < D.topGrade := lt_of_le_of_ne le fun eq => ne
    (D.legal.nonminimal ((hd.closed _).mp A.tables.univ_closed) nm
      (by erw [hd.trace_top,← hd.grade_map]; exact eq) _
      (Finset.mem_inter.mpr ⟨ix,Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩))
  let A' := A.appendBlock hd.restrict_top_row
  let dlaw : D.tables.Lawful (finalTop D.label) (fun i => ↑(D.tables.row (finalTop D.label) i)) :=
    Tables.permitted_lawful D.legal (.inl fun _ _ => rfl)
  let D' := D.appendBlock dlaw
  have hd' : A'.Embeds D' (Fin.castAddEmb k) := ⟨hd.closed,hd.order,hd.row,fun i => by
    change (A.label i).or _ = (D.label _).or _
    rw [hd.label]⟩
  let Y := Uniform.departing (Fin 1) j (Order.lt_succ ξ)
  obtain ⟨U,u⟩ := strip (Generic.empty_embeds A' (emptyMap a))
    (Generic.empty_embeds Y (Fin.castAddEmb 1)) False
  have project := Order.le_succ ξ
  let P := U.project ξ project
  have hp : A.Embeds P (Fin.castAddEmb 1) := A.project_appendBlock hd.restrict_top_row ▸
    u.left.project_embeds project
  have hg : A'.atGrade ξ = A.topGrade := by
    unfold atGrade; rw [← A'.top_after_projection project,A.project_appendBlock]; rfl
  have dy : Y.atGrade ξ = D.topGrade :=
    Uniform.grade j ⟨0,mem_startingMask.mpr le_rfl⟩
  have gu := (u.grade ξ).trans (by rw [hg,dy,max_eq_right le])
  have gp : P.topGrade = D.topGrade := by unfold topGrade P; rw [U.top_after_projection]; exact gu
  have start i (hi : i ∈ finalTop A.label) : Fin.castAdd 1 i ∈ startingMask U.label ξ := by
    rw [← U.top_after_projection project]
    exact mem_finalTop.mpr ((hp.label i).symm.trans (mem_finalTop.mp hi))
  have offset i (hi : i ∈ finalTop A.label) :
      (U.label (Fin.castAdd 1 i)).offset ξ =
        ↑(D.tables.row (finalTop D.label) (Fin.castAdd k i)) :=
    (congrArg (Stamp.offset ξ) (u.left.label i).symm).trans (A.append_offset hd.restrict_top_row hi)
  have low : (U.label (Fin.castAdd 1 x)).offset ξ < U.atGrade ξ := by
    rw [offset x hx,gu]; exact_mod_cast lt_of_le_of_ne (D.tables.row_le_grade ix) ne
  obtain ⟨G,s⟩ := strip hd' u.left False
  have gd : D'.atGrade ξ = D.topGrade := by
    unfold atGrade; rw [← D'.top_after_projection project,D.project_appendBlock]; rfl
  refine ⟨P,hp,fun m => strict.ne ((hp.fixed_grade m).trans gp),⟨gp,fun i hi => ?_⟩,
    G.project ξ project,D.project_appendBlock dlaw ▸ s.left.project_embeds project,
    s.right.project_embeds project,?_⟩
  · have row := U.tables.low_forces_row (U.blocks ξ (Order.lt_succ ξ)) (start x hx) low _ (start i hi)
    erw [offset i hi,show U.tables.grade _ = D.topGrade from gu,
      min_eq_left (ENat.natCast_le_natCast.mpr (D.tables.row_le_grade
        (mem_finalTop.mpr ((hd.label i).symm.trans (mem_finalTop.mp hi)))))] at row
    unfold P; rw [U.top_after_projection]
    exact ENat.natCast_inj.mp row.symm
  · unfold Fixed; rw [G.top_after_projection]
    exact s.right.minimal_start_of_low ((s.grade ξ).trans (max_eq_right (gd.trans gu.symm).le))
      (start x hx) low

end VCSimpler.Chart

namespace VCSimpler.Reading

open Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {a k : ℕ} {A : Chart (Fin a) ξ} {D : Chart (Fin (a+k)) ξ} {xs : Fin a → M}

/-- All finite donors obey the three tests, including over the empty root. -/
theorem Receiver.occurs_iff (r : Receiver ξ l) (hd : A.Embeds D (Fin.castAddEmb k)) (o : Occurs l A xs) :
    (∃ ys : Fin k → M, Occurs l D (Fin.append xs ys)) ↔
      ↑D.topGrade ≤ gradeBound ξ l ∧ Accepts D (limiting ξ l ∘ xs) ∧
        (Determines l (Set.range xs) ξ → D.Fixed (Fin.castAddEmb k)) := by
  refine ⟨r.tests hd o,?_⟩
  rintro ⟨bound,cap,det⟩
  by_cases m : D.Fixed (Fin.castAddEmb k)
  · exact r.one.finite r.1 hd (fun _ => m) le_top o
  obtain ⟨P,hp,free,trace,G,left,right,fixed⟩ := one_point_test hd m
  obtain ⟨ys,op⟩ := (r.occurs_one_iff hp o).mpr
    ⟨trace.1 ▸ bound,(trace.accepts hd hp _).mp cap,fun h => (m (det h)).elim⟩
  obtain ⟨zs,og,eq⟩ := r.one.extend r.1 right (fun _ => fixed) le_top op
  let ds := zs ∘ Fin.castAdd 1
  have root (i : Fin a) : ds (Fin.castAdd k i) = xs i := by
    have := congrFun eq (Fin.castAdd 1 i)
    simpa only [ds,Function.comp_apply,donor_left,Fin.append_left,Fin.coe_castAddEmb] using this
  refine ⟨ds ∘ Fin.natAdd a,?_⟩
  rw [show Fin.append xs (ds ∘ Fin.natAdd a) = ds by
    funext i; induction i using Fin.addCases <;> simp [root]]
  exact og.pull r.1 left

/-- One finite cover decides the whole bounded list, including requests
of arbitrary length. The same finite test works on every larger cover. -/
theorem Receiver.finite_window (r : Receiver ξ l) (A : Context ξ l) (m : ℕ) :
    ∃ B ≥ A, ∀ C ≥ B, ∀ P ≤ A, ∀ {q} (D : Chart (Fin (P.size+q)) ξ),
      P.chart.Embeds D (Fin.castAddEmb q) → D.topGrade ≤ m →
      ((∃ ys : Fin q → M, Occurs l D (Fin.append P.point ys)) ↔ P.Allows C D) := by
  obtain ⟨B,ab,stable⟩ := A.window r.1 m
  refine ⟨B,ab,?_⟩
  intro C bc P pa q D hd hm
  rw [stable C bc P pa D hd hm]
  by_cases fixed : D.Fixed (Fin.castAddEmb q)
  · exact iff_of_true (r.one.finite r.1 hd (fun _ => fixed) le_top P.occurs) (.inl fixed)
  rw [r.occurs_iff hd P.occurs]
  simp [fixed]

/-- The testing point depends only on the two charts, so the *same* point request
tests the finite donor in every receiver over every occurrence of the root. -/
theorem single_test (hd : A.Embeds D (Fin.castAddEmb k)) (nm : ¬ D.Fixed (Fin.castAddEmb k)) :
    ∃ P : Chart (Fin (a+1)) ξ, A.Embeds P (Fin.castAddEmb 1) ∧ ¬ P.Fixed (Fin.castAddEmb 1) ∧
      ∀ (M : Type*) [chartLanguage.Structure M] (l : M → Stamp) (xs : Fin a → M),
        Receiver ξ l → Occurs l A xs →
          ((∃ ys : Fin k → M, Occurs l D (Fin.append xs ys)) ↔
            ∃ ys : Fin 1 → M, Occurs l P (Fin.append xs ys)) := by
  obtain ⟨P,hp,free,t,_⟩ := one_point_test hd nm
  refine ⟨P,hp,free,fun _ _ _ _ r o => ?_⟩
  rw [r.occurs_iff hd o,r.occurs_one_iff hp o,t.1,t.accepts hd hp]
  simp [nm,free]

/-- Even a nonminimal donor of arbitrary size can be repeated with
all new points outside a prescribed finite set. Start with its one-point
test and keep the subsequent minimal steps fresh. -/
theorem Receiver.fresh_finite (r : Receiver ξ l) (hd : A.Embeds D (Fin.castAddEmb k))
    (o : Occurs l A xs) (copy : ∃ ys : Fin k → M, Occurs l D (Fin.append xs ys)) (F : Finset M) :
    ∃ ys : Fin k → M, Occurs l D (Fin.append xs ys) ∧ ∀ i, ys i ∉ F := by
  let good (x : M) := x ∈ Set.range xs ∨ x ∉ F
  have extend {n m} {B : Chart (Fin n) ξ} {U : Chart (Fin m) ξ} {f : Fin n ↪ Fin m}
      (emb : B.Embeds U f) (fixed : U.Fixed f) {ys} (occ : Occurs l B ys) (ok : ∀ i, good (ys i)) :
      ∃ zs, Occurs l U zs ∧ zs ∘ f = ys ∧ ∀ i, good (zs i) := by
    refine extend_inside (need := True) (K := ⊤) r.1 good ?_ emb (fun _ => fixed) le_top occ ok
    intro n C E step fix le vs ov
    obtain ⟨ws,ow,out⟩ := r.fresh_one step ov (r.one _ C E step fix le vs ov) F
    exact ⟨ws,ow,fun i => .inr (Subsingleton.elim 0 i ▸ out)⟩
  have realize : ∃ ds, Occurs l D ds ∧ ds ∘ Fin.castAdd k = xs ∧ ∀ i, good (ds i) := by
    by_cases fixed : D.Fixed (Fin.castAddEmb k)
    · exact extend hd fixed o (fun _ => .inl (Set.mem_range_self _))
    obtain ⟨P,hp,_,t,G,left,right,fix⟩ := one_point_test hd fixed
    obtain ⟨g,c,d⟩ := r.tests hd o copy
    have hit := (r.occurs_one_iff hp o).mpr
      ⟨t.1 ▸ g,(t.accepts hd hp _).mp c,fun h => (fixed (d h)).elim⟩
    obtain ⟨ys,op,out⟩ := r.fresh_one hp o hit F
    have ok (i) : good (Fin.append xs ys i) := by
      induction i using Fin.addCases with
      | left j => rw [Fin.append_left]; exact .inl (Set.mem_range_self _)
      | right j => rw [Fin.append_right]; exact .inr (Subsingleton.elim 0 j ▸ out)
    obtain ⟨zs,og,eq,keep⟩ := extend right fix op ok
    refine ⟨_,og.pull r.1 left,funext fun i => ?_,fun _ => keep _⟩
    simpa only [Function.comp_apply,donor_left,Fin.append_left,Fin.coe_castAddEmb]
      using congrFun eq (Fin.castAdd 1 i)
  obtain ⟨ds,occ,rfl,ok⟩ := realize
  have app : Occurs l D (Fin.append (ds ∘ Fin.castAdd k) (ds ∘ Fin.natAdd a)) := by
    simpa only [Function.comp_def, Fin.append_castAdd_natAdd] using occ
  refine ⟨_,app,fun i => (ok _).resolve_left ?_⟩
  rintro ⟨j,hj⟩
  exact (Fin.append_injective_iff.mp (diagram_of_names r.1 app.1).1).2.2 j i hj

end VCSimpler.Reading
