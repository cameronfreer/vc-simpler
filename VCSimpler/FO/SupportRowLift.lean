module

public import VCSimpler.FO.SupportGrade

/-! # A prefix-compatible lift with priority for one recorded round

The lift is defined on arbitrary schedules. Its correctness uses legality
of the input, but its dependency on finite prefixes does not. The only
look-ahead is to the cap at the common grade.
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

/-- A feasible preferred mask has priority. Otherwise use the empty
output for an empty trace and keep the current output for an unchanged
nonempty trace. Only the residual case needs a choice of lift. -/
def chooseNext (p : Data X) (A U V preferred : Finset X) : Finset X :=
  let ok := fun W => Change p.part p.grade U W ∧ W ∩ A = V
  if ok preferred then preferred
  else if V = ∅ then ∅
  else if U ∩ A = V then U
  else Classical.epsilon ok

theorem chooseNext_ok {U V F : Finset X} (e : ∃ W, Change p.part p.grade U W ∧ W ∩ A = V) :
    Change p.part p.grade U (chooseNext p A U V F) ∧ chooseNext p A U V F ∩ A = V := by
  unfold chooseNext
  dsimp only
  split
  · assumption
  · split
    next empty => exact ⟨Change.empty p.grade_zero_iff U, (empty_inter _).trans empty.symm⟩
    next =>
      split
      next same => exact ⟨Change.refl _,same⟩
      next => exact Classical.epsilon_spec e

def initial (p : Data X) (B A : Finset X) (r : Seq X) : Seq X :=
  if r (p.grade B) = B ∩ A then fun _ => B else p.cuts B

/-- Subsequent cutoffs use only the previous output and the new input. -/
def lift (p : Data X) (B A : Finset X) (u r : Seq X) : Seq X
  | 0 => initial p B A r 0
  | t+1 => if t+1 ≤ p.grade B then initial p B A r (t+1)
    else chooseNext p A (lift p B A u r t) (r (t+1)) (u (t+1))

theorem lift_low (le : t ≤ p.grade B) : lift p B A u r t = initial p B A r t := by
  cases t with
  | zero => rfl
  | succ t => rw [lift,ite_eq_left le]

theorem lift_same (p : Data X) (B A : Finset X) (u : Seq X) (le : p.grade B ≤ k)
    (e : Same k r s) : Same k (lift p B A u r) (lift p B A u s) := by
  have init : initial p B A r = initial p B A s := by unfold initial; rw [e _ le]
  intro t ht
  induction t with
  | zero => rw [lift,lift,init]
  | succ t ih =>
    rw [lift,lift,init,ih (by omega),e _ ht]

theorem lift_initial (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (l : Legal p.part p.grade p.cuts (B ∩ A) r) :
    Legal p.part p.grade p.cuts B (initial p B A r) ∧
      Same (p.grade B) (restrictTo A (initial p B A r)) r := by
  unfold initial
  split
  next full =>
    refine ⟨⟨fun _ _ => rfl,fun _ => Subset.refl _,.inr fun _ _ => rfl,
      Change.refl _,fun _ _ => Change.refl _⟩,fun t ht => ?_⟩
    exact Subset.antisymm (full.ge.trans (l.subset ht)) (legal_sub l t)
  next low =>
    refine ⟨row_self cell cl b,?_⟩
    rw [cuts_tie cell cl b a eq]
    intro t ht
    exact (l.cap_of_low (by rwa [eq]) t (ht.trans eq.ge)).symm

theorem lift_legal (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (u : Seq X) (l : Legal p.part p.grade p.cuts (B ∩ A) r) :
    Legal p.part p.grade p.cuts B (lift p B A u r) ∧ restrictTo A (lift p B A u r) = r := by
  obtain ⟨init,tr⟩ := lift_initial cell cl b a eq l
  let f := lift p B A u r
  have high (t) (ht : p.grade B ≤ t) (sub : f t ⊆ B) (hit : f t ∩ A = r t) :
      Change p.part p.grade (f t) (f (t+1)) ∧ f (t+1) ∩ A = r (t+1) := by
    have move := l.step t (eq.le.trans ht)
    rw [← hit] at move
    obtain ⟨W,hw,wa,_⟩ := (cell.tests cl (sub.trans b) a).lifts move
    conv => lhs; rhs; unfold f; rw [lift,ite_eq_right (by omega : ¬t+1 ≤ p.grade B)]
    conv => rhs; lhs; lhs; unfold f; rw [lift,ite_eq_right (by omega : ¬t+1 ≤ p.grade B)]
    exact chooseNext_ok ⟨W,hw,wa⟩
  have all (t) : f t ⊆ B ∧ f t ∩ A = r t := by
    induction t with
    | zero =>
      exact ⟨legal_sub init 0,tr 0 (Nat.zero_le _)⟩
    | succ t ih =>
      rcases le_or_gt (t+1) (p.grade B) with le | gt
      · unfold f
        rw [lift_low le]
        exact ⟨legal_sub init _,tr _ le⟩
      have m := high t (by omega) ih.1 ih.2
      exact ⟨m.1.1.trans ih.1,m.2⟩
  have steps (t) (ht : p.grade B ≤ t) := (high t ht (all t).1 (all t).2).1
  refine ⟨⟨?_,?_,?_,?_,steps⟩,funext fun t => (all t).2⟩
  · intro t ht
    by_cases le : t ≤ p.grade B
    · rw [lift_low le]; exact init.positive t ht
    have z := (p.grade_zero_iff B).mp (by omega)
    exact Subset.antisymm (all t).1 (by rw [z]; exact empty_subset _)
  · intro t
    rcases le_or_gt (t+1) (p.grade B) with le | gt
    · rw [lift_low le,lift_low (by omega : t ≤ p.grade B)]
      exact init.nested t
    exact (steps t (by omega)).1
  · rcases init.cap with c | c
    · exact .inl fun t ht => (lift_low ht).trans (c t ht)
    · exact .inr fun t ht => (lift_low ht).trans (c t ht)
  · rw [lift_low le_rfl]; exact init.start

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

/-- Priority is exact when the input is the trace of the recorded schedule. -/
theorem lift_priority (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (l : Legal p.part p.grade p.cuts B u) :
    lift p B A u (restrictTo A u) = u := by
  have low (t) (ht : t ≤ p.grade B) : lift p B A u (restrictTo A u) t = u t := by
    rw [lift_low ht,initial]
    split
    next full => exact (constant_lift cell cl b a eq l le_rfl full t ht).symm
    next ne =>
      have diff : u (p.grade B) ≠ B := fun same => ne (by rw [restrict_apply,same])
      exact (l.cap_of_low diff t ht).symm
  funext t
  induction t with
  | zero => exact low 0 (Nat.zero_le _)
  | succ t ih =>
    by_cases le : t+1 ≤ p.grade B
    · exact low _ le
    rw [lift,ite_eq_right le,ih,chooseNext]
    exact ite_eq_left ⟨l.step t (by omega),rfl⟩

/-- Even partial agreement with the recorded root schedule suffices for
priority up to the cutoff, including steps with no change at the root. -/
theorem lift_priority_prefix (cell : Union.Presented p C) (cl : InterClosed p.part)
    (b : B ⊆ C) (a : p.part A) (eq : p.grade (B ∩ A) = p.grade B)
    (l : Legal p.part p.grade p.cuts B u) (le : p.grade B ≤ k)
    (tr : Same k r (restrictTo A u)) : Same k (lift p B A u r) u := by
  have same := lift_same p B A u le tr
  rwa [lift_priority cell cl b a eq l] at same

end
end VCSimpler.FO.Unsigned.SupportRow
