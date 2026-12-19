module

public import VCSimpler.FO.SupportGrade

/-! # A lift that commutes with renaming

The equal-grade tests defining a reduction are implications between
containments. Hence feasible lifts with a prescribed trace have a least
member. We use it after the priority and default cases of §2, both for
lifting across a piece and for lifting across a predecessor ideal.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


abbrev Seq (X : Type) := ℕ → Finset X

def restrictTo (A : Finset X) (r : Seq X) : Seq X := fun t => r t ∩ A

@[simp] theorem restrict_apply : restrictTo A r t = r t ∩ A := rfl

theorem restrict_twice (sub : A ⊆ C) (r : Seq X) :
    restrictTo A (restrictTo C r) = restrictTo A r := by
  funext t
  rw [restrict_apply,restrict_apply,inter_assoc,inter_eq_right.mpr sub]; rfl

def clip (k : ℕ) (r : Seq X) : Seq X := fun t => if t ≤ k then r t else ∅

omit [DecidableEq X] in
theorem clip_low (le : t ≤ k) : clip k r t = r t := ite_eq_left le
omit [DecidableEq X] in
theorem clip_high (lt : k < t) : clip k r t = ∅ := ite_eq_right lt.not_ge

theorem restrict_clip (A : Finset X) (k : ℕ) (r : Seq X) :
    restrictTo A (clip k r) = clip k (restrictTo A r) := by
  funext t
  by_cases ht : t ≤ k
  · simp only [restrict_apply,clip_low ht]
  · simp only [restrict_apply,clip_high (Nat.lt_of_not_ge ht),empty_inter]

def Same (k : ℕ) (r s : Seq X) : Prop := ∀ t ≤ k, r t = s t

omit [DecidableEq X] in
theorem Same.symm (e : Same k r s) : Same k s r := fun t ht => (e t ht).symm
omit [DecidableEq X] in
theorem Same.trans (e : Same k r s) (f : Same k s u) : Same k r u :=
  fun t ht => (e t ht).trans (f t ht)
omit [DecidableEq X] in
theorem Same.mono {l : ℕ} (e : Same k r s) (le : l ≤ k) : Same l r s :=
  fun t ht => e t (ht.trans le)
theorem Same.restrict (e : Same k r s) (A : Finset X) :
    Same k (restrictTo A r) (restrictTo A s) :=
  fun t ht => congrArg (· ∩ A) (e t ht)

omit [DecidableEq X] in
theorem same_clip (k : ℕ) (r : Seq X) : Same k (clip k r) r := fun _ ht => clip_low ht

omit [DecidableEq X] in
theorem Same.ext (e : Same k r s) (br : ∀ t, k < t → r t = ∅)
    (bs : ∀ t, k < t → s t = ∅) : r = s := by
  funext t
  rcases le_or_gt t k with le | gt
  · exact e t le
  exact (br t gt).trans (bs t gt).symm

theorem legal_sub {F : Finset X → Prop} {g : Finset X → ℕ}
    {v : Finset X → Seq X} (l : Legal F g v B r) (t : ℕ) : r t ⊆ B := by
  have sub := l.subset (Nat.zero_le t)
  rwa [l.positive 0 (by decide)] at sub

theorem reaches {F : Finset X → Prop} {g : Finset X → ℕ}
    {v : Finset X → Seq X} (l : Legal F g v B r) (le : g B ≤ t) : Change F g B (r t) := by
  induction le with
  | refl => exact l.start
  | step le ih => exact ih.trans (l.step _ le)

theorem row_self (cell : Union.Presented p C) (cl : InterClosed p.part) (b : B ⊆ C) :
    Legal p.part p.grade p.cuts B (p.cuts B) := by
  have sub (t) : p.cuts B t ⊆ C := (filter_subset _ _).trans b
  simpa only [inter_eq_left.mpr b,inter_eq_left.mpr (sub _)] using
    (cell.tests cl b cell.part).legal

theorem cuts_tie (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B) :
    restrictTo A (p.cuts B) = p.cuts (B ∩ A) := by
  funext t
  ext x
  simp only [restrict_apply,Data.cuts,mem_filter,mem_inter]
  have ag := (cell.tests cl b a).agree eq
  by_cases hx : x ∈ B ∩ A
  · rw [ag x hx]; tauto
  · simp only [mem_inter] at hx; tauto

/-- Equal grades force constant prefixes to stay constant on the entire cell. -/
theorem constant_lift (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (l : Legal p.part p.grade p.cuts B r) (le : p.grade B ≤ k)
    (full : r k ∩ A = B ∩ A) : Same k r (fun _ => B) := by
  have whole := (reaches l le).rigid (cl cell.part a) cell.part inter_subset_left b
    (by rw [← inter_assoc,inter_eq_left.mpr b,eq])
    (by rw [← inter_assoc,inter_eq_left.mpr ((legal_sub l k).trans b),
      ← inter_assoc,inter_eq_left.mpr b,full])
  intro t ht
  exact Subset.antisymm (legal_sub l t) (whole ▸ l.subset ht)

end
end VCSimpler.FO.Unsigned.SupportRow

namespace VCSimpler.FO.Unsigned.FaceTransport
open Finset UnsignedCode SupportGrade SupportRow
open scoped Classical
noncomputable section


variable {X : Type} [DecidableEq X] {P : Finset X → Prop} {g : Finset X → ℕ}
  {v : Finset X → Seq X} {A U B C V : Finset X} {r s u : Seq X} {k t : ℕ}

/-- Intersection of all reductions of U with trace V. -/
def least (P : Finset X → Prop) (g : Finset X → ℕ) (A U V : Finset X) : Finset X :=
  U.filter fun x => ∀ W, Change P g U W → W ∩ A = V → x ∈ W

theorem least_spec (ex : ∃ W, Change P g U W ∧ W ∩ A = V) :
    Change P g U (least P g A U V) ∧ least P g A U V ∩ A = V := by
  obtain ⟨W,c,w⟩ := ex
  have sub : least P g A U V ⊆ U := filter_subset _ _
  have below {T} (d : Change P g U T) (e : T ∩ A = V) : least P g A U V ⊆ T :=
    fun _ h => (mem_filter.mp h).2 T d e
  refine ⟨⟨sub,?_⟩,Subset.antisymm ((inter_subset_inter_right (below c w)).trans w.le) ?_⟩
  · intro F E a b fe eq fix
    refine Subset.antisymm (inter_subset_inter_right sub) ?_
    intro x hx
    obtain ⟨xu,xe⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨xu,?_⟩,xe⟩
    intro T d e
    have fixed : T ∩ F = U ∩ F := Subset.antisymm (inter_subset_inter_right d.1)
      (fix.ge.trans (inter_subset_inter_right (below d e)))
    exact (mem_inter.mp ((d.2 a b fe eq fixed).ge hx)).1
  · intro x hx
    obtain ⟨xw,xa⟩ := mem_inter.mp (w.ge hx)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨c.1 xw,fun _ _ e => (mem_inter.mp (e.ge hx)).1⟩,xa⟩

def nextMask (P : Finset X → Prop) (g : Finset X → ℕ) (A U V F : Finset X) : Finset X :=
  if Change P g U F ∧ F ∩ A = V then F
  else if V = ∅ then ∅
  else if U ∩ A = V then U
  else least P g A U V

theorem nextMask_spec (z : ∀ W ⊆ U, g W = 0 ↔ W = ∅) {F : Finset X}
    (ex : ∃ W, Change P g U W ∧ W ∩ A = V) :
    Change P g U (nextMask P g A U V F) ∧ nextMask P g A U V F ∩ A = V := by
  unfold nextMask
  split
  · assumption
  split
  next e =>
    refine ⟨⟨empty_subset _,?_⟩,(empty_inter _).trans e.symm⟩
    intro A C _ _ _ eq fix
    rw [empty_inter] at fix ⊢
    exact ((z _ inter_subset_left).mp
      (eq.symm.trans ((z _ inter_subset_left).mpr fix.symm))).symm
  split
  next e => exact ⟨Change.refl _,e⟩
  exact least_spec ex

/-- The input cap determines the entire initial segment. After the cap,
each step consults just the preferred mask and the next trace. -/
def run (P : Finset X → Prop) (g : Finset X → ℕ) (v : Finset X → Seq X)
    (B A : Finset X) (u r : Seq X) : Seq X
  | 0 => if r (g B) = B ∩ A then B else v B 0
  | t+1 => if t+1 ≤ g B then (if r (g B) = B ∩ A then B else v B (t+1))
    else nextMask P g A (run P g v B A u r t) (r (t+1)) (u (t+1))

theorem run_low (le : t ≤ g B) : run P g v B A u r t =
    if r (g B) = B ∩ A then B else v B t := by
  cases t with
  | zero => rfl
  | succ t => rw [run,ite_eq_left le]

theorem run_same (P : Finset X → Prop) (g : Finset X → ℕ) (v : Finset X → Seq X)
    (B A : Finset X) (u : Seq X) (le : g B ≤ k) (e : Same k r s) :
    Same k (run P g v B A u r) (run P g v B A u s) := by
  intro t ht
  induction t with
  | zero => rw [run,run,e _ le]
  | succ t ih => rw [run,run,e _ le,ih (by omega),e _ ht]

theorem run_legal (z : ∀ W ⊆ B, g W = 0 ↔ W = ∅)
    (eq : g (B ∩ A) = g B) (self : Legal P g v B (v B))
    (tie : restrictTo A (v B) = v (B ∩ A)) (law : ∀ W ⊆ B, Lifts P g W A)
    (u : Seq X) (l : Legal P g v (B ∩ A) r) :
    Legal P g v B (run P g v B A u r) ∧ restrictTo A (run P g v B A u r) = r := by
  let F := run P g v B A u r
  have low (t) (ht : t ≤ g B) : F t ⊆ B ∧ F t ∩ A = r t := by
    unfold F
    rw [run_low ht]
    split
    next full => exact ⟨Subset.refl _,Subset.antisymm (full.ge.trans (l.subset ht)) (legal_sub l t)⟩
    next ne =>
      exact ⟨legal_sub self _,(congrFun tie t).trans
        (l.cap_of_low (by rwa [eq]) t (ht.trans eq.ge)).symm⟩
  have high (t) (ht : g B ≤ t) (sub : F t ⊆ B) (hit : F t ∩ A = r t) :
      Change P g (F t) (F (t+1)) ∧ F (t+1) ∩ A = r (t+1) := by
    have move := l.step t (eq.le.trans ht)
    rw [← hit] at move
    obtain ⟨W,hw,wa,_⟩ := law _ sub move
    have step : F (t+1) = nextMask P g A (F t) (r (t+1)) (u (t+1)) := by
      unfold F; rw [run,ite_eq_right (by omega : ¬ t+1 ≤ g B)]
    rw [step]
    exact nextMask_spec (fun W wu => z W (wu.trans sub)) ⟨W,hw,wa⟩
  have all (t) : F t ⊆ B ∧ F t ∩ A = r t := by
    induction t with
    | zero => exact low 0 (Nat.zero_le _)
    | succ t ih =>
      rcases le_or_gt (t+1) (g B) with le | gt
      · exact low _ le
      have m := high t (by omega) ih.1 ih.2
      exact ⟨m.1.1.trans ih.1,m.2⟩
  have steps (t) (ht : g B ≤ t) := (high t ht (all t).1 (all t).2).1
  refine ⟨⟨?_,?_,?_,?_,steps⟩,funext fun t => (all t).2⟩
  · intro t ht
    by_cases le : t ≤ g B
    · rw [run_low le,self.positive t ht,ite_self]
    have empty := (z B (Subset.refl _)).mp (by omega)
    exact Subset.antisymm (all t).1 (by rw [empty]; exact empty_subset _)
  · intro t
    rcases le_or_gt (t+1) (g B) with le | gt
    · rw [run_low le,run_low (by omega : t ≤ g B)]
      split
      · exact Subset.refl _
      exact self.nested _
    exact (steps t (by omega)).1
  · by_cases full : r (g B) = B ∩ A
    · exact .inr fun t ht => (run_low ht).trans (ite_eq_left full)
    exact .inl fun t ht => (run_low ht).trans (ite_eq_right full)
  · rw [run_low le_rfl]
    split
    · exact Change.refl _
    exact self.start

variable {p : Data X}

abbrev cellRun (p : Data X) := run p.part p.grade p.cuts

theorem cell_legal (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (u : Seq X) (l : Legal p.part p.grade p.cuts (B ∩ A) r) :
    Legal p.part p.grade p.cuts B (cellRun p B A u r) ∧ restrictTo A (cellRun p B A u r) = r :=
  run_legal (fun W _ => p.grade_zero_iff W) eq (row_self cell cl b)
    (cuts_tie cell cl b a eq) (fun _ w => (cell.tests cl (w.trans b) a).lifts) u l

theorem cell_priority (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (l : Legal p.part p.grade p.cuts B u) :
    cellRun p B A u (restrictTo A u) = u := by
  funext t
  induction t with
  | zero => exact (show cellRun p B A u (restrictTo A u) 0 = u 0 by
      rw [cellRun,run_low (Nat.zero_le _),l.positive 0 (by decide),
        (row_self cell cl b).positive 0 (by decide),ite_self])
  | succ t ih =>
    unfold cellRun at *
    by_cases le : t+1 ≤ p.grade B
    · rw [run_low le]
      split
      next full => exact (constant_lift cell cl b a eq l le_rfl full _ le).symm
      next ne =>
        have diff : u (p.grade B) ≠ B := fun same => ne (by rw [restrict_apply,same])
        exact (l.cap_of_low diff _ le).symm
    rw [run,ite_eq_right le,ih,nextMask]
    exact ite_eq_left ⟨l.step t (by omega),rfl⟩

end
end VCSimpler.FO.Unsigned.FaceTransport
