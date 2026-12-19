module

public import VCSimpler.Census

/-! # Recovering the next block by removing sources in the adjacent graph -/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context Coding Tables

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {x y : M} {d : ℕ}

/-- The grade predicate and the arrows use only the original unary and binary relations. -/
def Grade (x : M) (d : ℕ) : Prop :=
  ∃ A : BaseChart 1, Names A (fun _ => x) ∧ A.val.grade Finset.univ = d

def Arrow (y x : M) : Prop :=
  ∃ d, Grade x d ∧ Grade y (d+1) ∧ ∃ P : BaseChart 2, Names P ![x,y] ∧
    P.val.MinimalOver Finset.univ {1}

theorem Grade.chart (r : Receiver ξ l) (hx : l x = none) (g : Grade x d) :
    ∃ A : Chart (Fin 1) ξ, Occurs l A (fun _ => x) ∧ A.topGrade = d := by
  obtain ⟨P,h,p⟩ := g
  let A := r.1.namedChart P (fun _ => x) h
  have eq : finalTop A.label = Finset.univ :=
    Finset.eq_univ_of_forall fun _ => mem_finalTop.mpr hx
  exact ⟨A,⟨h,fun _ => rfl⟩,by unfold Chart.topGrade; rw [eq]; exact p⟩

theorem Grade.unique {j} (r : Receiver ξ l) (hx : l x = none)
    (g : Grade x d) (g' : Grade x j) : d = j := by
  obtain ⟨A,o,rfl⟩ := g.chart r hx
  obtain ⟨B,p,rfl⟩ := g'.chart r hx
  let C : Context ξ l := ⟨1,A,_,o⟩
  let D : Context ξ l := ⟨1,B,_,p⟩
  exact le_antisymm (grade_mono r.1 (show C ≤ D from Set.Subset.rfl))
    (grade_mono r.1 (show D ≤ C from Set.Subset.rfl))

theorem grade_exists (r : Receiver ξ l) (x : M) : ∃ d, Grade x d := by
  obtain ⟨A,o⟩ := singleton_occurs r.1 x
  exact ⟨_,A.base,o.1,rfl⟩

theorem Grade.le (r : Receiver ξ l) (hx : l x = none) (g : Grade x d) :
    ↑d ≤ limiting ξ l x := by
  obtain ⟨A,o,rfl⟩ := g.chart r hx
  let C : Context ξ l := ⟨1,A,_,o⟩
  have h : 0 ∈ finalTop A.label := mem_finalTop.mpr ((o.2 0).symm.trans hx)
  have e : A.topGrade = A.tables.row (finalTop A.label) 0 :=
    le_antisymm (Finset.sup_le fun i _ => by rw [Subsingleton.elim i 0])
      (A.tables.row_le_grade h)
  rw [e]
  exact (C.limiting_lawful r.1).row_le h

private theorem pair_mono {p : Tables (Fin 2)} {r : Fin 2 → ℕ∞}
    (leg : p.Legal) (law : p.Lawful Finset.univ r) (fix : p.MinimalOver Finset.univ {1}) :
    r 1 ≤ r 0 := by
  have grade : ↑(p.grade Finset.univ) ≤ r 1 := by
    have full := (leg.minimal (p.singleton_closed 1) fix).1
    have e := (leg.minimal (p.singleton_closed 1) fix).2 1 (by simp)
    have le : p.grade Finset.univ ≤ p.row Finset.univ 1 := by
      rw [e,← full]
      simp [Tables.grade]
    exact (ENat.natCast_le_natCast.mpr le).trans (law.row_le (Finset.mem_univ _))
  have thin : p.Thin (threshold Finset.univ r (r 1)) Finset.univ := by
    cases h : r 1 using ENat.recTopCoe with
    | top => exact survivors_thin law
    | coe n =>
      have lower := ENat.natCast_le_natCast.mp (grade.trans_eq h)
      clear h
      induction n, lower using Nat.le_induction with
      | base => exact law.start
      | succ n hn ih => exact p.order.le_trans _ _ _ (law.step n hn) ih
  have eq := fix _ thin (by ext i; fin_cases i <;> simp)
  exact (mem_threshold.mp (show 0 ∈ threshold Finset.univ r (r 1) by rw [eq]; simp)).2

theorem Arrow.mono (r : Receiver ξ l) (hx : l x = none) (hy : l y = none)
    (a : Arrow y x) : limiting ξ l y ≤ limiting ξ l x := by
  obtain ⟨_,_,_,P,h,fix⟩ := a
  let C : Context ξ l := ⟨_,r.1.namedChart P _ h,_,h,fun _ => rfl⟩
  have top : finalTop C.chart.label = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    fin_cases i
    · exact mem_finalTop.mpr hx
    · exact mem_finalTop.mpr hy
  have law := C.limiting_lawful r.1
  rw [top] at law
  exact pair_mono P.property law fix

/-- A single incoming step can preserve any requested finite bound.
The third point certifies the bound on the new neighbor. -/
theorem incoming (r : Receiver ξ l) (hx : l x = none) (g : Grade x d)
    {n : ℕ} (lt : d < n) (ge : ↑n ≤ limiting ξ l x) :
    ∃ y, Arrow y x ∧ l y = none ∧ ↑n ≤ limiting ξ l y := by
  obtain ⟨A,o,ga⟩ := g.chart r hx
  let a : ℕ+ := ⟨d+1,Nat.succ_pos _⟩
  let Y := topPoint ξ a
  let f := Fin.castAddEmb (n := 0) 1
  obtain ⟨P,s⟩ := strip (Generic.empty_embeds A (emptyMap 1)) (Generic.empty_embeds Y f) False
  have gy : Y.topGrade = d+1 := topPoint_grade ξ a
  have fixed := s.right_min (.inr ⟨ga.le.trans ((Nat.le_succ d).trans_eq gy.symm),
    fun m => (Nat.succ_ne_zero d) (gy.symm.trans ((fixed_empty_iff Y f).mp m)),topPoint_flat ξ a⟩)
  have gp := (s.right.fixed_grade fixed).symm.trans gy
  let m : ℕ+ := ⟨n,by omega⟩
  obtain ⟨U,e,_,gu,flat,_⟩ := uniform_extension P m (gp.le.trans lt)
  change U.topGrade = n at gu
  have au : A.Embeds U (Fin.castAddEmb 2) := s.left.comp e
  have cap : Accepts (a := 1) (b := 2) U (limiting ξ l ∘ fun _ : Fin 1 => x) := by
    apply (Embeds.accepts_iff (a := 1) (b := 2) au _).mpr
    right
    intro i _
    change ↑U.topGrade = min (limiting ξ l x) (↑U.topGrade)
    rw [gu,min_eq_right ge]
  have full := ge.trans (limiting_le r.1 hx)
  let B : Context ξ l := ⟨_,A,_,o⟩
  have nd : ¬ Determines l (Set.range B.point) ξ := fun det => lt.not_ge
    ((ENat.natCast_le_natCast.mp (full.trans_eq (B.determining_grade r.1 det))).trans_eq ga)
  obtain ⟨ys,c⟩ := (r.occurs_iff (a := 1) (k := 2) au o).mpr ⟨by rwa [gu],cap,fun det => (nd det).elim⟩
  let zs := Fin.append (fun _ : Fin 1 => x) ys
  let i := (donorInclusion (emptyMap 1) 1) 0
  let y := zs (Fin.castAdd 1 i)
  have op := c.pull r.1 e
  have oy := op.pull r.1 s.right
  have hy : l y = none := oy.2 0
  have namedY : Names Y.base (fun _ => y) := by
    convert oy.1 using 1
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  have gy' : Grade y (d+1) := ⟨Y.base,namedY,Uniform.grade a ⟨0, Finset.mem_univ 0⟩⟩
  have namedP : Names P.base ![x,y] := by
    convert op.1 using 1
    funext j
    fin_cases j <;> rfl
  have pts : finalTop P.label = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    fin_cases j
    · exact mem_finalTop.mpr ((s.left.label 0).symm.trans ((o.2 0).symm.trans hx))
    · exact mem_finalTop.mpr (s.right.label 0).symm
  have fix' : P.tables.MinimalOver Finset.univ {1} := by
    unfold Fixed at fixed
    rw [pts, show carrier (donorInclusion (emptyMap 1) 1) = {1} by decide] at fixed
    exact fixed
  refine ⟨y,⟨d,g,gy',P.base,namedP,fix'⟩,hy,?_⟩
  let C : Context ξ l := ⟨_,U,zs,c⟩
  have ht : Fin.castAdd 1 i ∈ finalTop U.label := mem_finalTop.mpr ((c.2 _).symm.trans hy)
  rw [← gu, ← flat _ ht]
  exact (C.limiting_lawful r.1).row_le ht

/-- Simultaneous source deletion, using just the unweighted arrows. -/
def Rounds (T : M → Prop) : ℕ → M → Prop
  | 0 => T
  | i+1 => fun x => Rounds T i x ∧ ∃ y, Arrow y x ∧ Rounds T i y

theorem Rounds.mem {T : M → Prop} {i : ℕ} (h : Rounds T i x) : T x := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih h.1

theorem rounds_iff (r : Receiver ξ l) (hx : l x = none) (g : Grade x d) (i : ℕ) :
    Rounds (fun z => l z = none) i x ↔ ↑(d+i) ≤ limiting ξ l x := by
  induction i generalizing x d with
  | zero => exact iff_of_true hx (g.le r hx)
  | succ i ih =>
    simp only [Rounds, ih hx g]
    constructor
    · rintro ⟨_,y,a,h⟩
      have hy : l y = none := h.mem
      have gy : Grade y (d+1) := by
        obtain ⟨j,u,v,_⟩ := a
        rw [g.unique r hx u]; exact v
      rw [show d + i.succ = d+1+i by omega]
      exact ((ih hy gy).mp h).trans (a.mono r hx hy)
    · intro le
      obtain ⟨y,a,hy,b⟩ := incoming r hx g (show d < d+i.succ by omega) le
      refine ⟨(ENat.natCast_le_natCast.mpr (by omega)).trans le,y,a,?_⟩
      obtain ⟨j,u,v,_⟩ := a
      apply (ih hy v).mpr
      rw [← g.unique r hx u,show d+1+i = d+i.succ by omega]
      exact b

theorem all_rounds (r : Receiver ξ l) (x : M) :
    (∀ i, Rounds (fun z => l z = none) i x) ↔ l x = none ∧ limiting ξ l x = ⊤ := by
  constructor
  · intro h
    have hx : l x = none := h 0
    obtain ⟨d,g⟩ := grade_exists r x
    refine ⟨hx,?_⟩
    by_contra ne
    let n := (limiting ξ l x).toNat
    have b := (rounds_iff r hx g (n+1)).mp (h _)
    have := ENat.natCast_le_natCast.mp (b.trans_eq (ENat.natCast_toNat ne).symm)
    unfold n at this
    omega
  · rintro ⟨hx,e⟩ i
    obtain ⟨_,g⟩ := grade_exists r x
    exact (rounds_iff r hx g i).mpr (e.symm ▸ le_top)

/-- One whole block. The carrier can have arbitrary cardinality. -/
theorem prune_successor {q : M → Stamp} (v : Receiver (Order.succ ξ) q)
    (proj : ∀ x, (q x).project ξ = l x) (x : M) :
    (∀ i, Rounds (fun z => l z = none) i x) ↔ q x = none := by
  have r : Receiver ξ l := (funext proj) ▸ receiver_project v (Order.le_succ ξ)
  rw [all_rounds r]
  constructor
  · rintro ⟨hx,e⟩
    have off := (successor_offset v proj hx).trans e
    rcases Stamp.offset_at_successor (v.1.visible x)
        (Stamp.project_eq_none.mp ((proj x).trans hx)) with h | ⟨d,h⟩
    · exact h
    · simp [h,Stamp.offset] at off
  · intro h
    have hx : l x = none := (proj x).symm.trans (by rw [h]; rfl)
    exact ⟨hx,(successor_offset v proj hx).symm.trans (by rw [h]; rfl)⟩

end VCSimpler.Reading
