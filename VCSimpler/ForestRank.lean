module

public import VCSimpler.RecordView
public import Mathlib.SetTheory.Ordinal.Rank

/-! # A sharp rank bound for the forest and for the tree with a common root

The extra root is essential when the last top is empty. In that case all
individual ranks are below the last cut but their successors are cofinal.
-/

@[expose] public section

namespace VCSimpler.Reading

open Ordinal Order Chart Context

variable {M : Type} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {x : M}

theorem survives_rank (α : Ordinal.{0}) (x : M) :
    Survives α x ↔ ∀ h : Acc Arrow x, α ≤ h.rank := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rw [Survives]
    constructor
    · intro s h
      refine le_of_forall_lt fun β lt => ?_
      obtain ⟨y,a,t⟩ := s β lt
      exact ((ih β lt y).mp t (h.inv a)).trans_lt (h.rank_lt_of_rel a)
    · intro all β lt
      by_contra no
      have each (y : M) (a : Arrow y x) : ∃ h : Acc Arrow y, h.rank < β := by
        have ne : ¬ Survives β y := fun t => no ⟨y,a,t⟩
        simpa [ih β lt y] using ne
      have hx : Acc Arrow x := Acc.intro x fun y a => (each y a).choose
      apply lt.not_ge
      refine (all hx).trans ?_
      rw [Acc.rank_eq]
      exact Ordinal.iSup_le fun y => succ_le_of_lt (each y.val y.property).choose_spec

theorem erased_rank (α : Ordinal.{0}) (x : M) :
    ErasedAt α x ↔ ∃ h : Acc Arrow x, h.rank = α := by
  rw [ErasedAt,survives_rank,survives_rank]
  push Not
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨h,le_antisymm (lt_succ_iff.mp e) (p h)⟩
  · rintro ⟨h,rfl⟩
    exact ⟨fun _ => le_rfl,h,lt_succ _⟩

/-- The rank of a new root with every vertex below it. -/
noncomputable def rootRank (h : WellFounded (Arrow (M := M))) : Ordinal.{0} :=
  ⨆ x, succ (h.apply x).rank

theorem below_root (h : WellFounded (Arrow (M := M))) (α : Ordinal.{0}) :
    α < rootRank h ↔ ∃ x : M, Survives α x := by
  rw [rootRank,Ordinal.lt_iSup_iff]
  exact exists_congr fun x => by rw [lt_succ_iff,survives_rank]; exact ⟨fun le _ => le,fun t => t _⟩

/-- At the grade-one end of a downward path the offset is at least the
initial grade. Thus the last possible finite round is really attained. -/
theorem full_round (r : Receiver ξ l) (i : ℕ)
    (ge : ↑(i+1 : ℕ) ≤ gradeBound ξ l) : ∃ x : M, Survives (ω * ξ + i) x := by
  let d : ℕ+ := ⟨i+1,Nat.succ_pos _⟩
  obtain ⟨xs,o⟩ := r.has_point d ge
  have top : l (xs 0) = none := o.2 0
  have g : Grade (xs 0) (i+1) := by
    refine ⟨(topPoint ξ d).base,?_,Uniform.grade d ⟨0, Finset.mem_univ 0⟩⟩
    convert o.1 using 1
    funext j
    rw [Subsingleton.elim j 0]
  have down (m : ℕ) (x : M) (hx : l x = none) (gm : Grade x (m+1)) :
      ∃ y, l y = none ∧ Grade y 1 ∧ limiting ξ l x ≤ limiting ξ l y := by
    induction m generalizing x with
    | zero => exact ⟨x,hx,gm,le_rfl⟩
    | succ m ih =>
      obtain ⟨z,a,hz,gz⟩ := outgoing r hx gm (Nat.succ_pos _)
      obtain ⟨y,hy,gy,b⟩ := ih z hz gz
      exact ⟨y,hy,gy,(a.mono r hz hx).trans b⟩
  obtain ⟨y,hy,gy,b⟩ := down i _ top g
  exact ⟨y,(survives_round r hy gy i).mpr (by rw [Nat.add_comm]; exact (g.le r top).trans b)⟩

/-- A singleton of grade one can depart at any positive offset. -/
theorem grade_one_stamp (r : Receiver ξ l) {β} (lt : β < ξ) (n : ℕ+) :
    ∃ x : M, Grade x 1 ∧ l x = some (β,n) := by
  let D : Chart (Fin 1) ξ :=
    { tables := Uniform.tables _ 1
      legal := Uniform.legal 1
      label := fun _ => some (β,n)
      visible := fun _ => by simp [Stamp.project,lt]
      blocks := by
        intro γ _
        apply Uniform.lawful_of_cap
        refine Or.inr fun i hi => ?_
        rw [Uniform.grade 1 ⟨i,hi⟩]
        exact min_eq_right (by
          by_cases b : β = γ
          · simpa [Stamp.offset,b] using (ENat.natCast_le_natCast.mpr (show 1 ≤ n.val from n.pos))
          · simp [Stamp.offset,b]) }
  have z : finalTop D.label = ∅ := by ext; simp [D,finalTop]
  obtain ⟨xs,o⟩ := (r.age D).mpr (by simp [Chart.topGrade,D.tables.grade_eq_zero_iff.mpr z])
  refine ⟨xs 0,⟨D.base,?_,Uniform.grade 1 ⟨0,Finset.mem_univ 0⟩⟩,o.2 0⟩
  convert o.1 using 1
  funext i
  rw [Subsingleton.elim i 0]

theorem erased_before (r : Receiver ξ l) {α : Ordinal.{0}} (lt : α < ω * ξ) :
    ∃ x : M, ErasedAt α x := by
  have small := (lt_mul_iff_div_lt omega0_ne_zero).mp lt
  obtain ⟨i,e⟩ := lt_omega0.mp (Ordinal.mod_lt α omega0_ne_zero)
  obtain ⟨x,g,h⟩ := grade_one_stamp r small ⟨i+1,Nat.succ_pos _⟩
  have t := (read_stamp r small g i).mpr ⟨_,h,Nat.add_comm _ _⟩
  rw [← e,Ordinal.div_add_mod] at t
  exact ⟨_,t⟩

theorem finite_bound_rank (r : Receiver ξ l) {K : ℕ} (eq : gradeBound ξ l = K) :
    ∃ h : WellFounded (Arrow (M := M)), rootRank h = ω * ξ + K := by
  have stop (x : M) : ¬ Survives (ω * ξ + K) x := by
    intro h
    have hx := (survives_top r x).mp (h.mono le_self_add)
    obtain ⟨d,g⟩ := grade_exists r x
    have b := ENat.natCast_le_natCast.mp (((survives_round r hx g K).mp h).trans
      ((limiting_le r.1 hx).trans_eq eq))
    have := g.pos r hx
    omega
  have wf : WellFounded (Arrow (M := M)) := ⟨fun x => by
    by_contra bad
    exact stop x ((survives_rank _ _).mpr fun h => (bad h).elim)⟩
  refine ⟨wf,le_antisymm (le_of_not_gt fun lt => ?_) ?_⟩
  · obtain ⟨x,h⟩ := (below_root wf _).mp lt
    exact stop x h
  · cases K with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      refine le_of_forall_lt fun α lt => (below_root wf _).mpr ?_
      obtain ⟨x,s,_⟩ := erased_before r lt
      exact ⟨x,s⟩
    | succ i =>
      rw [Nat.cast_succ,← add_assoc,← succ_eq_add_one]
      exact succ_le_of_lt ((below_root wf _).mpr (full_round r i eq.ge))

theorem unbounded_rank (r : Receiver ξ l) (h : Records ξ l (.inr ⊤)) (x : M) :
    ¬ Acc Arrow x ↔ l x = none := by
  constructor
  · exact fun n => (survives_top r x).mp ((survives_rank _ _).mpr fun a => (n a).elim)
  · intro hx a
    induction a with
    | intro x _ ih =>
      obtain ⟨d,g⟩ := grade_exists r x
      have high := (generic_constant r h x hx).trans h.1
      obtain ⟨y,e,hy,_⟩ := incoming r hx g (Nat.lt_succ_self d) (by rw [high]; exact le_top)
      exact ih y e hy

/-- Bound all well-founded predecessor trees, including the tree whose
first move chooses a vertex. No effectiveness assumptions enter here. -/
def RankCut (M : Type) [chartLanguage.Structure M] (α : Ordinal.{0}) :=
  (∀ x : M, ∀ a : Acc Arrow x, a.rank < ω * α) ∧
  (∀ h : WellFounded (Arrow (M := M)), rootRank h < ω * α)

private theorem advance_fails_cut (r : Receiver ξ l) (α : Ordinal.{0}) (lt : α < ξ) :
    ¬ RankCut M α := by
  intro cut
  have step : ω * α < ω * ξ := mul_lt_mul_of_pos_left lt omega0_pos
  obtain ⟨x,e⟩ := erased_before r step
  obtain ⟨a,eq⟩ := (erased_rank _ _).mp e
  exact (cut.1 x a).ne eq

theorem Records.unbounded (r : Receiver ξ l) {t} (h : Records ξ l t)
    (eq : gradeBound ξ l = ⊤) : t = .inr ⊤ := by
  rcases t with ⟨j,b⟩|K
  · obtain ⟨_,A,det,_⟩ := h
    exact ((ENat.natCast_lt_top _).ne ((determining_grade r.1 A det).symm.trans eq)).elim
  · exact congrArg Sum.inr (h.1.symm.trans eq)

/-- An intrinsic version of the degree-spectrum test, valid at every cut.
The countable effective argument uses α fixed by left multiplication by ω. -/
theorem rankCut_iff (r : Receiver ξ l) {t : Tag} (h : Records ξ l t) (α : Ordinal.{0}) :
    RankCut M α ↔ ξ < α ∨ (ξ = α ∧ t = .inr ⊤) := by
  rcases lt_or_ge α ξ with lt | le
  · exact iff_of_false (advance_fails_cut r α lt)
      (fun o => o.elim lt.asymm (fun a => lt.ne a.1.symm))
  cases eq : gradeBound ξ l using ENat.recTopCoe with
  | top =>
    have high := h.unbounded r eq
    subst t
    refine iff_of_true ⟨?_,?_⟩ (le.eq_or_lt.elim (fun z => .inr ⟨z,rfl⟩) Or.inl)
    · intro x a
      have lt : a.rank < ω * ξ := by
        by_contra! big
        have s := (survives_rank _ x).mpr fun _ => big
        exact (unbounded_rank r h x).mpr ((survives_top r x).mp s) a
      exact lt.trans_le (by gcongr)
    · intro wf
      obtain ⟨xs,o⟩ := r.has_point 1 (by rw [eq]; exact le_top)
      exact ((unbounded_rank r h (xs 0)).mpr (o.2 0) (wf.apply _)).elim
  | coe K =>
    obtain ⟨wf,rank⟩ := finite_bound_rank r eq
    constructor
    · intro cut
      have lt := cut.2 wf
      rw [rank] at lt
      exact .inl (lt_of_le_of_ne le fun e => lt.not_ge (by rw [e]; exact le_self_add))
    · rintro (lt|⟨_,rfl⟩)
      · have cap : rootRank wf < ω * α := by
          have step : ω * succ ξ ≤ ω * α := by have := succ_le_of_lt lt; gcongr
          rw [Ordinal.mul_succ] at step
          rw [rank]
          exact lt_of_lt_of_le (by have := natCast_lt_omega0 K; gcongr) step
        refine ⟨fun x a => lt_trans ?_ cap,fun _ => cap⟩
        exact (below_root wf _).mpr ⟨x,(survives_rank _ _).mpr fun _ => le_rfl⟩
      · exact ((ENat.natCast_lt_top _).ne (eq.symm.trans h.1)).elim

end VCSimpler.Reading
