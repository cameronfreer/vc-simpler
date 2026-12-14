module

public import VCSimpler.PathSize
public import VCSimpler.ColoredStrip

/-! # The symmetric part of the graph detects determining singletons -/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context Coding Tables

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {x y : M}

def Loose (x y : M) : Prop :=
  ∃ d, Grade x d ∧ Grade y d ∧ ∃ P : BaseChart 2, Names P ![x,y] ∧ P.val.grade Finset.univ = d ∧
    ¬ P.val.MinimalOver Finset.univ {0} ∧ ¬ P.val.MinimalOver Finset.univ {1}

def Link (x y : M) := Loose x y ∨ Loose y x

/-- All three tests (equal grades, a free pair, an adjacent arrow) are local. -/
def Edge (x y : M) := Arrow x y ∨ Link x y

theorem Link.symm (h : Link x y) : Link y x := Or.symm h

theorem Loose.free (r : Receiver ξ l) (hx : l x = none) (hy : l y = none)
    (h : Loose x y) : ¬ Determines l {x} ξ ∧ ¬ Determines l {y} ξ := by
  obtain ⟨_,_,_,P,h,_,a,b⟩ := h
  let C : Context ξ l := ⟨_,r.1.namedChart P _ h,_,h,fun _ => rfl⟩
  have t : finalTop C.chart.label = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    fin_cases j
    · exact mem_finalTop.mpr hx
    · exact mem_finalTop.mpr hy
  have idx (i : Fin 2) : indices C.point {C.point i} = {i} := by
    ext j
    simp [mem_indices,(C.injective r.1).eq_iff]
  have fixed (i : Fin 2) (det : Determines l {C.point i} ξ) : P.val.MinimalOver Finset.univ {i} := by
    have m := det _ C.chart C.point C.occurs (Set.singleton_subset_iff.mpr ⟨i,rfl⟩)
    rw [t,idx] at m
    exact m
  exact ⟨fun m => a (fixed 0 m),fun m => b (fixed 1 m)⟩

private theorem free_pair (A : Chart (Fin 1) ξ) (p : 0 < A.topGrade) :
    ∃ P : Chart (Fin 2) ξ, A.Embeds P (Fin.castAddEmb 1) ∧
      A.Embeds P (donorInclusion (emptyMap 1) 1) ∧ P.topGrade = A.topGrade ∧
      ¬ P.Fixed (Fin.castAddEmb 1) ∧ ¬ P.Fixed (donorInclusion (emptyMap 1) 1) := by
  have law (c : Fin 1 → ℕ) : A.tables.ColorLaw c := by
    intro V B cl _ m i hi
    refine ⟨i,hi,?_,rfl⟩
    by_contra n
    have e : B ∩ V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      n ((Subsingleton.elim j i) ▸ (Finset.mem_inter.mp hj).2)
    have z := m ∅ (Tables.empty_thin A.legal B) (by simp [e])
    exact Finset.notMem_empty i (z.symm ▸ hi)
  let f := emptyMap 1
  let g := Fin.castAddEmb (n := 0) 1
  obtain ⟨P,a,b,_,gr,h,k⟩ := plain_strip (Generic.empty_embeds A f)
    (Generic.empty_embeds A g) (fun _ => 0) (law _) (law _)
  refine ⟨P,a,b,?_,fun m => p.ne' ((fixed_empty_iff A g).mp (h.mp m)),
    fun m => p.ne' ((fixed_empty_iff A f).mp (k.mp m))⟩
  simpa only [atGrade_self,max_self] using gr ξ

theorem link_iff (r : Receiver ξ l) (hx : l x = none) :
    (∃ y, Link x y ∧ l y = none) ↔ ¬ Determines l {x} ξ := by
  constructor
  · rintro ⟨y,h,hy⟩
    exact h.elim (fun a => (a.free r hx hy).1) (fun b => (b.free r hy hx).2)
  intro nd
  obtain ⟨d,g⟩ := grade_exists r x
  obtain ⟨A,o,ga⟩ := g.chart r hx
  obtain ⟨P,a,b,gr,m,n⟩ := free_pair A ((g.pos r hx).trans_eq ga.symm)
  have ge : (P.topGrade : ℕ∞) ≤ limiting ξ l x := by rw [gr,ga]; exact g.le r hx
  obtain ⟨ys,h⟩ := (r.occurs_one_iff a o).mpr
    ⟨ge.trans (limiting_le r.1 hx),⟨_,.inr (fun _ _ => rfl),fun _ _ => (min_eq_right ge).symm⟩,
      fun det => (nd (by simpa using det)).elim⟩
  let y := ys 0
  have ha : finalTop A.label = Finset.univ := Finset.eq_univ_of_forall fun i =>
    mem_finalTop.mpr ((o.2 i).symm.trans hx)
  have ht : finalTop P.label = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    fin_cases j
    · exact mem_finalTop.mpr ((a.label 0).symm.trans ((o.2 0).symm.trans hx))
    · exact mem_finalTop.mpr ((b.label 0).symm.trans ((o.2 0).symm.trans hx))
  have gy : Grade y d := by
    refine ⟨A.base,?_,?_⟩
    · convert (h.pull r.1 b).1 using 1
      funext j
      rw [Subsingleton.elim j 0]
      rfl
    · unfold Chart.topGrade at ga
      rw [ha] at ga
      exact ga
  have name : Names P.base ![x,y] := by
    convert h.1 using 1
    funext j
    fin_cases j <;> rfl
  have gd := gr.trans ga
  unfold Chart.topGrade at gd
  unfold Fixed at m n
  rw [ht] at gd
  rw [ht,show carrier (Fin.castAddEmb (n := 1) 1) = {0} by decide] at m
  rw [ht,show carrier (donorInclusion (emptyMap 1) 1) = {1} by decide] at n
  exact ⟨y,.inl ⟨d,g,gy,P.base,name,gd,m,n⟩,(h.2 1).trans (mem_finalTop.mp (by rw [ht]; simp))⟩

/-- The extra star on a terminal record. -/
def HasStar (l : M → Stamp) : Prop :=
  ∃ x, l x = none ∧ ¬ ∃ y, Link x y ∧ l y = none

theorem star_iff (r : Receiver ξ l) :
    HasStar l ↔ ∃ j, Records ξ l (.inl (j,true)) := by
  constructor
  · rintro ⟨x,hx,no⟩
    have det := not_not.mp (mt (link_iff r hx).mpr no)
    obtain ⟨d,g⟩ := grade_exists r x
    obtain ⟨A,o,ga⟩ := g.chart r hx
    let C : Context ξ l := ⟨1,A,_,o⟩
    refine ⟨d,g.pos r hx,C,?_,ga,iff_of_true ?_ rfl⟩
    · exact det.larger (Set.singleton_subset_iff.mpr ⟨0,rfl⟩)
    · exact fun i hi => le_antisymm (A.tables.row_le_grade hi)
        (Finset.sup_le fun j _ => by rw [Subsingleton.elim j i])
  · rintro ⟨j,pos,C,det,gr,flat⟩
    let d : ℕ+ := ⟨j,pos⟩
    obtain ⟨n,G,f,g,a,b,m,u⟩ := mutual_point (d := d) (flat.mpr rfl) gr
    obtain ⟨zs,o,sub⟩ := r.copy a m C.occurs
    let D : Context ξ l := ⟨_,G,zs,o⟩
    let P : Context ξ l := ⟨_,topPoint ξ d,_,o.pull r.1 b⟩
    have pd : P ≤ D := Set.range_comp_subset_range (⇑g) zs
    have idx : indices zs (Set.range P.point) = Chart.carrier g := by
      ext i
      rw [mem_indices,Chart.carrier,Finset.mem_map]
      simp only [Finset.mem_univ,true_and,Set.mem_range]
      exact ⟨fun ⟨j,hj⟩ => ⟨j,D.injective r.1 hj⟩,
        fun ⟨j,hj⟩ => ⟨j,congrArg zs hj⟩⟩
    have mp : D.Minimal P := by
      unfold Context.Minimal
      change G.tables.MinimalOver _ (indices zs _)
      rw [idx]
      exact u
    have dp := (determines_factor r.1 pd).mpr ⟨det.larger sub,mp⟩
    have ht : l (P.point 0) = none := P.occurs.2 0
    refine ⟨P.point 0,ht,fun e => (link_iff r ht).mp e ?_⟩
    apply dp.larger
    rintro _ ⟨i,rfl⟩
    exact congrArg P.point (Subsingleton.elim i 0)

end VCSimpler.Reading
