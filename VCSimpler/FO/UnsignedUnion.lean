module

public import VCSimpler.FO.UnsignedFinal
public import VCSimpler.FO.UnsignedAdmission
public import VCSimpler.FO.UnsignedSystems
public import VCSimpler.FO.UnsignedPrescription

/-! # The ordinary raw unsigned union

Work in coordinates on the union. The input table stores inherited masks
on either side. Its numerical data on crossing masks are ignored.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.Union

open Finset UnsignedCode

variable {X : Type} [DecidableEq X] [Fintype X] {p q : Data X}
  {C D A B : Finset X} {k : ℕ} {r : ℕ → Finset X}

/-- Local laws only on inherited masks, using the common part predicate. -/
structure Sides (p : Data X) (C D : Finset X) : Prop where
  cover : C ∪ D = univ
  left : p.part C
  right : p.part D
  empty : p.part ∅
  whole : p.part univ
  single : ∀ x, p.part {x}
  closed : InterClosed p.part
  proper : ∀ A, p.part A → A = univ ∨ A ⊆ C ∨ A ⊆ D
  mono : ∀ B, B ⊆ C ∨ B ⊆ D → ∀ A, p.part A → p.grade (B ∩ A) ≤ p.grade B
  legal : ∀ B, B ⊆ C ∨ B ⊆ D → ∀ A, p.part A →
    Legal p.part p.grade p.cuts (B ∩ A) (fun t => p.cuts B t ∩ A)
  agree : ∀ B, B ⊆ C ∨ B ⊆ D → ∀ A, p.part A → p.grade (B ∩ A) = p.grade B →
    ∀ x ∈ B ∩ A, p.row B x = p.row (B ∩ A) x
  lifts : ∀ B, B ⊆ C ∨ B ⊆ D → ∀ A, p.part A → Lifts p.part p.grade B A

def grade (p : Data X) (C D B : Finset X) : ℕ :=
  joint (p.grade (B ∩ (C ∩ D))) (p.grade (B ∩ C)) (p.grade (B ∩ D))

/-- Requirements on one trace of the new row. -/
structure Fits (p : Data X) (B : Finset X) (k : ℕ) (r : ℕ → Finset X) : Prop where
  legal : Legal p.part p.grade p.cuts B r
  bounded : ∀ t, k < t → r t = ∅
  tie : p.grade B = k → r = p.cuts B

omit [Fintype X] in
theorem Fits.sub (h : Fits p B k r) (t : ℕ) : r t ⊆ B := by
  simpa only [h.legal.positive 0 (by decide)] using h.legal.subset (Nat.zero_le t)

omit [Fintype X] in
theorem Fits.constant (lt : p.grade B < k) :
    Fits p B k (fun t => if t ≤ k then B else ∅) := by
  have stay : Legal p.part p.grade p.cuts B (fun _ => B) :=
    ⟨fun _ _ => rfl, fun _ => Subset.refl _, .inr (fun _ _ => rfl),
      Change.refl _, fun _ _ => Change.refl _⟩
  exact ⟨stay.truncate p.grade_zero_iff lt.le,fun _ ht => ite_eq_right ht.not_ge,
    fun eq => (lt.ne eq).elim⟩

omit [Fintype X] in
theorem cuts_high (p : Data X) (B : Finset X) {t : ℕ} (lt : p.grade B < t) :
    p.cuts B t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨mem,le⟩ := mem_filter.mp hx
  exact lt.not_ge (le.trans (p.le mem))

namespace Sides

variable (h : Sides p C D)
include h

theorem flip : Sides p D C := by
  refine ⟨by rw [union_comm,h.cover],h.right,h.left,h.empty,h.whole,h.single,h.closed,
    fun A a => (h.proper A a).imp_right Or.symm,?_,?_,?_,?_⟩
  · exact fun B b => h.mono B b.symm
  · exact fun B b => h.legal B b.symm
  · exact fun B b => h.agree B b.symm
  · exact fun B b => h.lifts B b.symm

theorem inherited (b : B ⊆ C ∨ B ⊆ D) : grade p C D B = p.grade B := by
  unfold grade
  rcases b with bc | bd
  · rw [← inter_assoc,inter_eq_left.mpr bc]
    exact (joint_left (h.mono B (.inl bc) D h.right) le_rfl).mpr rfl
  · rw [inter_comm C D,← inter_assoc,inter_eq_left.mpr bd]
    exact (joint_right le_rfl (h.mono B (.inr bd) C h.left)).mpr rfl

theorem mono_all (B A : Finset X) (a : p.part A) : grade p C D (B ∩ A) ≤ grade p C D B := by
  rcases h.proper A a with rfl | ac | ad
  · rw [inter_univ]
  · rw [h.inherited (.inl (inter_subset_right.trans ac))]
    have le := h.mono (B ∩ C) (.inl inter_subset_right) A a
    rw [inter_assoc,inter_eq_right.mpr ac] at le
    exact le.trans joint_bounds.1
  · rw [h.inherited (.inr (inter_subset_right.trans ad))]
    have le := h.mono (B ∩ D) (.inr inter_subset_right) A a
    rw [inter_assoc,inter_eq_right.mpr ad] at le
    exact le.trans joint_bounds.2

theorem square : Square p.part (grade p C D) C D := by
  refine ⟨h.closed,h.left,h.right,by rw [h.cover]; exact h.proper,?_,?_⟩
  · intro B A E a _ sub
    simpa only [inter_assoc,inter_eq_right.mpr sub] using h.mono_all (B ∩ E) A a
  · intro B _
    rw [h.inherited (.inl (inter_subset_right.trans inter_subset_left)),
      h.inherited (.inl inter_subset_right),h.inherited (.inr inter_subset_right)]
    rfl

theorem cuts_agree (b : B ⊆ C ∨ B ⊆ D) (a : p.part A)
    (eq : p.grade (B ∩ A) = p.grade B) (t : ℕ) :
    p.cuts B t ∩ A = p.cuts (B ∩ A) t := by
  ext x
  simp only [Data.cuts,mem_inter,mem_filter]
  by_cases hx : x ∈ B ∩ A
  · rw [h.agree B b A a eq x hx]; tauto
  · simp only [mem_inter] at hx
    tauto

theorem own (b : B ⊆ C ∨ B ⊆ D) (le : p.grade B ≤ k) : Fits p B k (p.cuts B) :=
  ⟨by simpa only [inter_univ] using h.legal B b univ h.whole,
    fun _ lt => cuts_high _ _ (le.trans_lt lt),fun _ => rfl⟩

/-- A tied side supplies its own row. Lift its overlap times onto the
other side, or use both original rows if both sides tie. -/
theorem tied (B : Finset X) (eq : grade p C D B = p.grade (B ∩ C)) :
    ∃ s, Fits p (B ∩ D) (grade p C D B) s ∧
      ∀ t, p.cuts (B ∩ C) t ∩ D = s t ∩ C := by
  have sub : B ⊆ C ∪ D := by rw [h.cover]; exact subset_univ _
  have a := h.closed h.left h.right
  have lc := h.square.tie sub
  rw [h.inherited (.inl inter_subset_right),h.inherited (.inr inter_subset_right),
    h.inherited (.inl (inter_subset_right.trans inter_subset_left))] at lc
  have rd : p.grade (B ∩ D ∩ C) = p.grade (B ∩ D) := by
    rw [inter_right_comm,inter_assoc]; exact (lc.mp eq).symm
  have right : B ∩ D ⊆ C ∨ B ∩ D ⊆ D := .inr inter_subset_right
  have left : B ∩ C ⊆ C ∨ B ∩ C ⊆ D := .inl inter_subset_right
  have bound : p.grade (B ∩ D) ≤ grade p C D B := joint_bounds.2
  rcases bound.eq_or_lt with tie | lt
  · have same : p.grade (B ∩ C ∩ D) = p.grade (B ∩ C) := by
      rw [inter_right_comm,rd,tie,eq]
    refine ⟨_,h.own right bound,fun t => ?_⟩
    rw [h.cuts_agree left h.right same,h.cuts_agree right h.left rd,inter_right_comm]
  · have root := h.legal _ left D h.right
    rw [inter_right_comm] at root
    obtain ⟨s,hs⟩ := root.lift_of_grade_eq rd (p.grade_zero_iff _).mp
      (h.own right le_rfl).legal
      (fun W w => h.lifts W (.inr (w.trans inter_subset_right)) C h.left)
      (fun t _ => h.cuts_agree right h.left rd t)
    refine ⟨_,⟨hs.legal.truncate p.grade_zero_iff bound,fun _ gt => ite_eq_right gt.not_ge,
      fun e => (lt.ne e).elim⟩,fun t => ?_⟩
    split
    · exact (hs.trace t).symm
    · rename_i gt
      rw [cuts_high p _ (eq ▸ lt_of_not_ge gt),empty_inter,empty_inter]

theorem pair (B : Finset X) :
    ∃ l r, Fits p (B ∩ C) (grade p C D B) l ∧ Fits p (B ∩ D) (grade p C D B) r ∧
      ∀ t, l t ∩ D = r t ∩ C := by
  have lc : p.grade (B ∩ C) ≤ grade p C D B := joint_bounds.1
  have rd : p.grade (B ∩ D) ≤ grade p C D B := joint_bounds.2
  rcases lc.eq_or_lt with eq | lt
  · obtain ⟨r,hr,fix⟩ := h.tied B eq.symm
    exact ⟨_,_,h.own (.inl inter_subset_right) lc,hr,fix⟩
  rcases rd.eq_or_lt with eq | low
  · have symm : grade p D C B = grade p C D B := by
      simp [grade,joint,inter_comm D C,max_comm,min_comm]
    obtain ⟨l,hl,fix⟩ := h.flip.tied B (symm.trans eq.symm)
    rw [symm] at hl
    exact ⟨_,_,hl,h.own (.inr inter_subset_right) rd,fun t => (fix t).symm⟩
  · refine ⟨_,_,Fits.constant lt,Fits.constant low,fun t => ?_⟩
    split
    · rw [inter_right_comm]
    · simp

end Sides

/-- Interface also allowing other choices of row, for example an occupied round's cap. -/
structure Rows (p q : Data X) (C D : Finset X) : Prop where
  parts : q.part = p.part
  grades : q.grade = grade p C D
  left : ∀ B, Fits p (B ∩ C) (q.grade B) (fun t => q.cuts B t ∩ C)
  right : ∀ B, Fits p (B ∩ D) (q.grade B) (fun t => q.cuts B t ∩ D)

omit [Fintype X] in
private theorem recover (s : ℕ → Finset X) (full : s 1 = B) (start : s 0 = B)
    (nested : ∀ t, s (t+1) ⊆ s t) (bound : ∀ t, k < t → s t = ∅) :
    ∃ d : X → ℕ, (∀ x ∈ B, 0 < d x ∧ d x ≤ k) ∧ (∀ x ∉ B, d x = 0) ∧
      ∀ t, (B.filter fun x => t ≤ d x) = s t := by
  let times (x : X) := (range (k+1)).filter fun t => x ∈ s t
  let d (x : X) := (times x).sup id
  have anti := antitone_nat_of_succ_le (f := s) nested
  have mem {x t} (hx : x ∈ s t) : x ∈ B := by rw [← start]; exact anti (Nat.zero_le t) hx
  have hit {x t} (hx : x ∈ s t) : t ∈ times x := by
    have le : t ≤ k := le_of_not_gt fun gt => by rw [bound t gt] at hx; contradiction
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),hx⟩
  have last (x) (hx : x ∈ B) : d x ∈ times x := by
    have ne : (times x).Nonempty := ⟨0, hit (by rwa [start])⟩
    obtain ⟨t,ht,e⟩ := exists_mem_eq_sup _ ne id
    change d x = t at e
    rwa [e]
  refine ⟨d,?_,?_,?_⟩
  · intro x hx
    refine ⟨le_sup (f := id) (hit (show x ∈ s 1 by rwa [full])),?_⟩
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (last x hx)).1)
  · intro x hx
    have eq : times x = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
      hx (mem (mem_filter.mp ht).2)
    simp [d,eq]
  · intro t
    ext x
    rw [mem_filter]
    exact ⟨fun h => anti h.2 (mem_filter.mp (last x h.1)).2,
      fun hx => ⟨mem hx,le_sup (f := id) (hit hx)⟩⟩

theorem Sides.rows (h : Sides p C D) : ∃ q, Rows p q C D := by
  choose l r hl hr fix using h.pair
  let s (B : Finset X) (t : ℕ) := l B t ∪ r B t
  have full (B) (t : ℕ) (ht : t ≤ 1) : s B t = B := by
    unfold s
    rw [(hl B).legal.positive t ht,(hr B).legal.positive t ht,
      ← inter_union_distrib_left,h.cover,inter_univ]
  have ex (B) := recover (k := grade p C D B) (s B) (full B 1 le_rfl)
    (full B 0 (by decide))
    (fun t => union_subset_union ((hl B).legal.nested t) ((hr B).legal.nested t))
    (fun t gt => by simp [s,(hl B).bounded t gt,(hr B).bounded t gt])
  choose d hd out cuts using ex
  let q : Data X := {
    part := p.part
    grade := grade p C D
    row := d
    empty := (h.inherited (.inl (empty_subset _))).trans p.empty
    bound := fun B => joint_card (p.bound _) (p.bound _)
    positive := fun hx => (hd _ _ hx).1
    le := fun hx => (hd _ _ hx).2
    outside := fun hx => out _ _ hx }
  have eq (B t) : q.cuts B t = l B t ∪ r B t := cuts B t
  refine ⟨q,rfl,rfl,?_,?_⟩
  · intro B
    have e : (fun t => q.cuts B t ∩ C) = l B := by
      funext t
      rw [eq,union_inter_distrib_right,inter_eq_left.mpr (((hl B).sub t).trans inter_subset_right),
        ← fix,union_eq_left.mpr inter_subset_left]
    rw [e]; exact hl B
  · intro B
    have e : (fun t => q.cuts B t ∩ D) = r B := by
      funext t
      rw [eq,union_inter_distrib_right,inter_eq_left.mpr (((hr B).sub t).trans inter_subset_right),
        fix,union_eq_right.mpr inter_subset_left]
    rw [e]; exact hr B

omit [Fintype X] in
private theorem changeCongr {f g : Finset X → ℕ} {P : Finset X → Prop} {W : Finset X}
    (eq : ∀ K, K ⊆ B → f K = g K) :
    Change P f B W ↔ Change P g B W := by
  unfold Change
  simp only [eq _ inter_subset_left]

omit [Fintype X] in
private theorem cuts_ext {b : Finset X} (e : ∀ t, p.cuts B t ∩ b = q.cuts (B ∩ b) t)
    {x} (hx : x ∈ B ∩ b) : p.row B x = q.row (B ∩ b) x := by
  have iff (t : ℕ) : t ≤ p.row B x ↔ t ≤ q.row (B ∩ b) x := by
    have h := congrArg (fun S => x ∈ S) (e t)
    simpa [Data.cuts,(mem_inter.mp hx).1,(mem_inter.mp hx).2] using h
  exact le_antisymm ((iff _).mp le_rfl) ((iff _).mpr le_rfl)

omit [Fintype X] in
private theorem reaches (h : Legal p.part p.grade p.cuts B r) (le : p.grade B ≤ k) :
    Change p.part p.grade B (r k) := by
  induction le with
  | refl => exact h.start
  | step le ih => exact ih.trans (h.step _ le)

namespace Rows

variable (h : Sides p C D) (w : Rows p q C D)
include h w

theorem square : Square q.part q.grade C D := by
  rw [w.parts,w.grades]
  exact h.square

theorem grade_eq (b : B ⊆ C ∨ B ⊆ D) : q.grade B = p.grade B := by
  rw [w.grades,h.inherited b]

theorem cuts_eq (b : B ⊆ C ∨ B ⊆ D) (t : ℕ) : q.cuts B t = p.cuts B t := by
  have eq := w.grade_eq h b
  have sub : q.cuts B t ⊆ B := filter_subset _ _
  rcases b with bc | bd
  · have f := w.left B
    rw [inter_eq_left.mpr bc] at f
    exact (inter_eq_left.mpr (sub.trans bc)).symm.trans (congrFun (f.tie eq.symm) t)
  · have f := w.right B
    rw [inter_eq_left.mpr bd] at f
    exact (inter_eq_left.mpr (sub.trans bd)).symm.trans (congrFun (f.tie eq.symm) t)

theorem row_eq (b : B ⊆ C ∨ B ⊆ D) (x : X) : q.row B x = p.row B x := by
  by_cases hx : x ∈ B
  · have iff (t : ℕ) : t ≤ q.row B x ↔ t ≤ p.row B x := by
      simpa [Data.cuts,hx] using congrArg (fun S => x ∈ S) (w.cuts_eq h b t)
    exact le_antisymm ((iff _).mp le_rfl) ((iff _).mpr le_rfl)
  · rw [p.outside hx,q.outside hx]

theorem change_iff (b : B ⊆ C ∨ B ⊆ D) {W : Finset X} :
    Change q.part q.grade B W ↔ Change p.part p.grade B W := by
  rw [w.parts]
  exact changeCongr fun _ sub => w.grade_eq h (b.imp (sub.trans ·) (sub.trans ·))

theorem transfer (b : B ⊆ C ∨ B ⊆ D) (leg : Legal p.part p.grade p.cuts B r) :
    Legal q.part q.grade q.cuts B r := by
  refine ⟨leg.positive,leg.nested,?_,?_,?_⟩
  · rw [w.grade_eq h b]
    simp only [w.cuts_eq h b]
    exact leg.cap
  · rw [w.grade_eq h b]
    exact (w.change_iff h b).mpr leg.start
  · intro t ht
    rw [w.grade_eq h b] at ht
    have sub := leg.subset (Nat.zero_le t)
    rw [leg.positive 0 (by decide)] at sub
    exact (w.change_iff h (b.imp (sub.trans ·) (sub.trans ·))).mpr (leg.step t ht)

theorem side_lifts (b : B ⊆ C ∨ B ⊆ D) (a : p.part A) : Lifts q.part q.grade B A := by
  intro R req
  have sub {K} (le : K ⊆ B) := b.imp (le.trans ·) (le.trans ·)
  obtain ⟨W,move,tr,eq⟩ := h.lifts B b A a ((w.change_iff h (sub inter_subset_left)).mp req)
  refine ⟨W,(w.change_iff h b).mpr move,tr,?_⟩
  rw [w.grade_eq h (sub move.1),w.grade_eq h (sub (req.1.trans inter_subset_left)),eq]

theorem lifts (B : Finset X) (a : p.part A) : Lifts q.part q.grade B A := by
  have sub : B ⊆ C ∪ D := by rw [h.cover]; exact subset_univ _
  rcases h.proper A a with rfl | ac | ad
  · exact Lifts.whole (subset_univ _)
  · have outer := (w.square h).lift_left sub
      (w.side_lifts h (.inr inter_subset_right) (h.closed h.left h.right))
    exact outer.trans (w.side_lifts h (.inl inter_subset_right) a) ac
  · rw [union_comm] at sub
    have outer := (w.square h).flip.lift_left sub
      (w.side_lifts h (.inl inter_subset_right) (h.closed h.right h.left))
    exact outer.trans (w.side_lifts h (.inr inter_subset_right) a) ad

theorem whole (B : Finset X) : Legal q.part q.grade q.cuts B (q.cuts B) := by
  refine ⟨fun _ ht => q.cuts_low B ht,q.cuts_nested B,.inl (fun _ _ => rfl),?_,?_⟩
  · have sub : B ⊆ C ∪ D := by rw [h.cover]; exact subset_univ _
    have bounds : p.grade (B ∩ C) ≤ q.grade B ∧ p.grade (B ∩ D) ≤ q.grade B := by
      rw [w.grades]; exact joint_bounds
    apply ((w.square h).change_iff sub (filter_subset _ _)).mpr
    exact ⟨(w.change_iff h (.inl inter_subset_right)).mpr (reaches (w.left B).legal bounds.1),
      (w.change_iff h (.inr inter_subset_right)).mpr (reaches (w.right B).legal bounds.2)⟩
  · intro t ht
    rw [cuts_high q B (Nat.lt_succ_of_le ht)]
    exact Change.empty q.grade_zero_iff _

private theorem inner {E : Finset X} (B : Finset X) (a : p.part A) (ae : A ⊆ E)
    (side : E ⊆ C ∨ E ⊆ D) (le : p.grade (B ∩ E) ≤ q.grade B)
    (fits : Fits p (B ∩ E) (q.grade B) (fun t => q.cuts B t ∩ E)) :
    Legal q.part q.grade q.cuts (B ∩ A) (fun t => q.cuts B t ∩ A) ∧
      (q.grade (B ∩ A) = q.grade B → ∀ t, q.cuts B t ∩ A = q.cuts (B ∩ A) t) := by
  have be :
    B ∩ E ⊆ C ∨ B ∩ E ⊆ D := side.imp (inter_subset_right.trans ·) (inter_subset_right.trans ·)
  have ba : B ∩ A ⊆ C ∨ B ∩ A ⊆ D :=
    side.imp ((inter_subset_right.trans ae).trans ·) ((inter_subset_right.trans ae).trans ·)
  have bound := h.mono _ be A a
  constructor
  · have leg := fits.legal.restrict h.closed a bound (h.legal _ be A a)
    simp only [inter_assoc,inter_eq_right.mpr ae] at leg
    exact w.transfer h ba leg
  · intro eq t
    rw [w.grade_eq h ba] at eq
    have same : p.grade (B ∩ E ∩ A) = q.grade B := by
      rw [inter_assoc,inter_eq_right.mpr ae,eq]
    have tie := le_antisymm le (same.ge.trans bound)
    have cut := h.cuts_agree be a (same.trans tie.symm) t
    rw [← congrFun (fits.tie tie) t] at cut
    simp only [inter_assoc,inter_eq_right.mpr ae] at cut
    rw [w.cuts_eq h ba]
    exact cut

theorem restriction (B : Finset X) (a : p.part A) :
    Legal q.part q.grade q.cuts (B ∩ A) (fun t => q.cuts B t ∩ A) ∧
      (q.grade (B ∩ A) = q.grade B → ∀ t, q.cuts B t ∩ A = q.cuts (B ∩ A) t) := by
  rcases h.proper A a with rfl | ac | ad
  · simp only [inter_univ]
    exact ⟨w.whole h B,fun _ _ => trivial⟩
  · exact w.inner h B a ac (.inl (Subset.refl _)) (by rw [w.grades]; exact joint_bounds.1)
      (w.left B)
  · exact w.inner h B a ad (.inr (Subset.refl _)) (by rw [w.grades]; exact joint_bounds.2)
      (w.right B)

theorem laws : Laws q := by
  have part : ∀ A, q.part A ↔ p.part A := fun _ => by rw [w.parts]
  refine ⟨(part _).mpr h.empty,(part _).mpr h.whole,fun x => (part _).mpr (h.single x),
    (w.square h).closed,?_,?_,?_,?_⟩
  · intro B A a
    rw [w.grades]
    exact h.mono_all B A ((part A).mp a)
  · exact fun B A a => (w.restriction h B ((part A).mp a)).1
  · exact fun B A a eq _ hx => cuts_ext ((w.restriction h B ((part A).mp a)).2 eq) hx
  · exact fun B A a => w.lifts h B ((part A).mp a)

end Rows

/-- The ordinary formula applies to every mask, including the final one.
The resulting table satisfies both block laws before completion. -/
theorem Sides.union (h : Sides p C D) :
    ∃ q : Data X, Laws q ∧ q.part = p.part ∧ q.grade = grade p C D ∧
      ∀ B, B ⊆ C ∨ B ⊆ D → q.grade B = p.grade B ∧ q.row B = p.row B := by
  obtain ⟨q,w⟩ := h.rows
  exact ⟨q,w.laws h,w.parts,w.grades,fun _ b => ⟨w.grade_eq h b,funext (w.row_eq h b)⟩⟩

/-- The four local obligations at a single inherited mask. -/
structure Local (p : Data X) (B A : Finset X) : Prop where
  mono : p.grade (B ∩ A) ≤ p.grade B
  legal : Legal p.part p.grade p.cuts (B ∩ A) (fun t => p.cuts B t ∩ A)
  agree : p.grade (B ∩ A) = p.grade B → ∀ x ∈ B ∩ A, p.row B x = p.row (B ∩ A) x
  lifts : Lifts p.part p.grade B A

section Enumeration
omit [Fintype X]
variable {m : ℕ} {f : Fin m ↪ X}

private theorem tr (f : Fin m ↪ X) (A : Finset X) :
    ∃ U : Finset (Fin m), U.map f = univ.map f ∩ A ∧
      ∀ V : Finset (Fin m), (V ∩ U).map f = V.map f ∩ A := by
  obtain ⟨U,_,eq⟩ := subset_map_iff.mp
    (show univ.map f ∩ A ⊆ univ.map f from inter_subset_left)
  refine ⟨U,eq.symm,fun V => ?_⟩
  rw [map_inter,← eq,← inter_assoc,inter_eq_left.mpr (map_subset_map.mpr (subset_univ _))]

private theorem red_map (cl : InterClosed p.part)
    (side : p.part (univ.map f)) {V W : Finset (Fin m)} :
    Change (enumerate p f).part (enumerate p f).grade V W ↔
      Change p.part p.grade (V.map f) (W.map f) := by
  constructor
  · intro h
    refine ⟨map_subset_map.mpr h.1,fun A E a e sub eq fix => ?_⟩
    obtain ⟨U,hu,au⟩ := tr f A
    obtain ⟨Z,hz,ez⟩ := tr f E
    have u : (enumerate p f).part U := by
      change p.part (U.map f); rw [hu]; exact cl side a
    have z : (enumerate p f).part Z := by
      change p.part (Z.map f); rw [hz]; exact cl side e
    have uz : U ⊆ Z := map_subset_map.mp (by
      rw [hu,hz]; exact inter_subset_inter_left sub : U.map f ⊆ Z.map f)
    have test := h.2 u z uz
    have wu : W ∩ U = V ∩ U := map_injective f (by rw [au,au,fix])
    have grade : (enumerate p f).grade (V ∩ U) = (enumerate p f).grade (V ∩ Z) := by
      simp only [enumerate,au,ez,eq]
    rw [← ez,← ez,test grade wu]
  · intro h
    refine ⟨map_subset_map.mp h.1,fun A E a e sub eq fix => map_injective f ?_⟩
    rw [map_inter,map_inter]
    apply h.2 (A := A.map f) (E := E.map f) a e (map_subset_map.mpr sub)
    · rw [← map_inter,← map_inter]; exact eq
    · rw [← map_inter,← map_inter,fix]

private theorem enum_local (cl : InterClosed p.part) (laws : Laws (enumerate p f))
    (sub : B ⊆ univ.map f) (a : p.part A) : Local p B A := by
  obtain ⟨V,_,rfl⟩ := subset_map_iff.mp sub
  obtain ⟨U,hu,eq⟩ := tr f A
  have side : p.part (univ.map f) := laws.whole
  have u : (enumerate p f).part U := by
    change p.part (U.map f); rw [hu]; exact cl side a
  have cuts (K : Finset (Fin m)) (t) :
      ((enumerate p f).cuts K t).map f = p.cuts (K.map f) t := by
    simp only [Data.cuts,enumerate,filter_map,Function.comp_def]
    rfl
  have row (t) : ((enumerate p f).cuts V t ∩ U).map f = p.cuts (V.map f) t ∩ A := by
    rw [eq,cuts]
  have g : p.grade (V.map f ∩ A) = (enumerate p f).grade (V ∩ U) := by rw [← eq]; rfl
  refine ⟨by rw [g]; exact laws.mono V U u,?_,?_,?_⟩
  · have h := laws.legal V U u
    constructor
    · intro t ht
      rw [← row,h.positive t ht,eq]
    · intro t
      rw [← row,← row]
      exact map_subset_map.mpr (h.nested t)
    · rcases h.cap with c | c
      · left
        intro t ht
        rw [← row,c t (g ▸ ht),cuts,eq]
      · right
        intro t ht
        rw [← row,c t (g ▸ ht),eq]
    · have test := (red_map cl side).mp h.start
      rwa [eq,row,← g] at test
    · intro t ht
      rw [← row,← row]
      exact (red_map cl side).mp (h.step t (g ▸ ht))
  · intro same x hx
    rw [← eq] at hx ⊢
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact laws.agree V U u (g.symm.trans same) i hi
  · intro R req
    rw [← eq] at req
    obtain ⟨T,_,rfl⟩ := subset_map_iff.mp req.1
    obtain ⟨W,move,fix,grade⟩ := laws.lifts V U u ((red_map cl side).mpr req)
    exact ⟨W.map f,(red_map cl side).mp move,by rw [← eq,fix],grade⟩

/-- One enumeration suffices, without any reindexing assumption. -/
def Presented (p : Data X) (C : Finset X) : Prop :=
  ∃ (n : ℕ) (f : Fin n ↪ X), univ.map f = C ∧ Laws (enumerate p f)

namespace Presented

theorem part (h : Presented p C) : p.part C := by
  obtain ⟨_,f,rfl,laws⟩ := h
  exact laws.whole

theorem inter (h : Presented p C) (a : p.part A) (b : p.part B)
    (ac : A ⊆ C) (bc : B ⊆ C) : p.part (A ∩ B) := by
  obtain ⟨_,f,rfl,laws⟩ := h
  obtain ⟨U,_,rfl⟩ := subset_map_iff.mp ac
  obtain ⟨V,_,rfl⟩ := subset_map_iff.mp bc
  rw [← map_inter]
  exact laws.inter (A := U) (E := V) a b

theorem single (h : Presented p C) {x : X} (hx : x ∈ C) : p.part {x} := by
  obtain ⟨_,f,rfl,laws⟩ := h
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  rw [← map_singleton]
  exact laws.single i

theorem tests (h : Presented p C) (cl : InterClosed p.part) (bc : B ⊆ C) (a : p.part A) :
    Local p B A := by
  obtain ⟨_,f,rfl,laws⟩ := h
  exact enum_local cl laws bc a

end Presented

end Enumeration

omit [Fintype X] in
private theorem mixed (l : Presented p C) (r : Presented p D) (root : p.part (C ∩ D))
    (a : p.part A) (b : p.part B) (ac : A ⊆ C) (bd : B ⊆ D) : p.part (A ∩ B) := by
  have small := r.inter b root bd inter_subset_right
  have sub : B ∩ (C ∩ D) ⊆ C := inter_subset_right.trans inter_subset_left
  have test := l.inter a small ac sub
  have eq : A ∩ B ∩ (C ∩ D) = A ∩ B :=
    inter_eq_left.mpr (inter_subset_inter ac bd)
  rwa [← inter_assoc,eq] at test

theorem of_presented (l : Presented p C) (r : Presented p D) (cover : C ∪ D = univ)
    (root : p.part (C ∩ D)) (whole : p.part univ)
    (proper : ∀ A, p.part A → A = univ ∨ A ⊆ C ∨ A ⊆ D) : Sides p C D := by
  have cl : InterClosed p.part := by
    intro A B a b
    rcases proper A a with rfl | ac | ad
    · rwa [univ_inter]
    · rcases proper B b with rfl | bc | bd
      · rwa [inter_univ]
      · exact l.inter a b ac bc
      · exact mixed l r root a b ac bd
    · rcases proper B b with rfl | bc | bd
      · rwa [inter_univ]
      · rw [inter_comm]
        exact mixed l r root b a bc ad
      · exact r.inter a b ad bd
  have tests (B) (b : B ⊆ C ∨ B ⊆ D) (A) (a : p.part A) : Local p B A :=
    b.elim (fun bc => l.tests cl bc a) (fun bd => r.tests cl bd a)
  refine ⟨cover,l.part,r.part,?_,whole,?_,cl,proper,
    fun B b A a => (tests B b A a).mono,fun B b A a => (tests B b A a).legal,
    fun B b A a => (tests B b A a).agree,fun B b A a => (tests B b A a).lifts⟩
  · obtain ⟨_,f,_,laws⟩ := l
    have e : p.part ((∅ : Finset _).map f) := laws.empty
    simpa using e
  · intro x
    have hx : x ∈ C ∪ D := by rw [cover]; exact mem_univ _
    exact (mem_union.mp hx).elim l.single r.single

/-- Two tables in common coordinates need agree only on the overlap. -/
structure SameOn (p q : Data X) (C : Finset X) : Prop where
  part : ∀ B, B ⊆ C → (p.part B ↔ q.part B)
  grade : ∀ B, B ⊆ C → p.grade B = q.grade B
  row : ∀ B, B ⊆ C → ∀ x ∈ B, p.row B x = q.row B x

namespace SameOn

omit [Fintype X]

theorem trans {r : Data X} (l : SameOn p q C) (h : SameOn q r C) : SameOn p r C :=
  ⟨fun B sub => (l.part B sub).trans (h.part B sub),
    fun B sub => (l.grade B sub).trans (h.grade B sub),
    fun B sub x hx => (l.row B sub x hx).trans (h.row B sub x hx)⟩

theorem enumerate_eq {n : ℕ} (h : SameOn p q C) (f : Fin n ↪ X) (eq : univ.map f = C) :
    enumerate p f = enumerate q f := by
  have sub (B : Finset (Fin n)) : B.map f ⊆ C := by
    rw [← eq]; exact map_subset_map.mpr (subset_univ _)
  have parts : (enumerate p f).part = (enumerate q f).part :=
    funext fun B => propext (h.part _ (sub B))
  have grades : (enumerate p f).grade = (enumerate q f).grade :=
    funext fun B => h.grade _ (sub B)
  have rows : (enumerate p f).row = (enumerate q f).row := by
    funext B x
    change p.row (B.map f) (f x) = q.row (B.map f) (f x)
    by_cases hx : f x ∈ B.map f
    · exact h.row _ (sub B) _ hx
    · rw [p.outside hx,q.outside hx]
  generalize enumerate p f = a, enumerate q f = b at parts grades rows ⊢
  cases a; cases b
  dsimp only at parts grades rows
  cases parts; cases grades; cases rows
  rfl

theorem presented (h : SameOn p q C) (l : Presented p C) : Presented q C := by
  obtain ⟨n,f,eq,laws⟩ := l
  exact ⟨n,f,eq,by rwa [← h.enumerate_eq f eq]⟩

end SameOn

/-- Select representatives of the inherited data. Values off both
sides will be replaced by the ordinary union construction. -/
def paste (p q : Data X) (C D : Finset X) : Data X where
  part B := B = univ ∨ (B ⊆ C ∧ p.part B) ∨ (B ⊆ D ∧ q.part B)
  grade B := if B ⊆ C then p.grade B else q.grade B
  row B := if B ⊆ C then p.row B else q.row B
  empty := by simp [p.empty]
  bound B := by split <;> first | exact p.bound B | exact q.bound B
  positive := by intro B x hx; split <;> first | exact p.positive hx | exact q.positive hx
  le := by intro B x hx; split <;> first | exact p.le hx | exact q.le hx
  outside := by intro B x hx; split <;> first | exact p.outside hx | exact q.outside hx

theorem paste_left (left : p.part C) (same : SameOn p q (C ∩ D)) :
    SameOn p (paste p q C D) C := by
  refine ⟨?_,fun B sub => (ite_eq_left sub).symm,?_⟩
  · intro B sub
    refine ⟨fun a => Or.inr (.inl ⟨sub,a⟩),?_⟩
    rintro (rfl | ⟨_,a⟩ | ⟨bd,b⟩)
    · rwa [Finset.Subset.antisymm sub (subset_univ _)]
    · exact a
    · exact (same.part B (subset_inter sub bd)).mpr b
  · intro B sub x _
    simp [paste,sub]

theorem paste_right (right : q.part D) (same : SameOn p q (C ∩ D)) :
    SameOn q (paste p q C D) D := by
  constructor
  · intro B sub
    refine ⟨fun a => Or.inr (.inr ⟨sub,a⟩),?_⟩
    rintro (rfl | ⟨bc,a⟩ | ⟨_,b⟩)
    · rwa [Finset.Subset.antisymm sub (subset_univ _)]
    · exact (same.part B (subset_inter bc sub)).mp a
    · exact b
  · intro B sub
    simp only [paste]
    split
    · rename_i bc; exact (same.grade B (subset_inter bc sub)).symm
    · rfl
  · intro B sub x hx
    simp only [paste]
    split
    · rename_i bc; exact (same.row B (subset_inter bc sub) x hx).symm
    · rfl

/-- Specification of the raw union in the original carrier. The displayed
formula has no exceptional mask. Completion is a separate operation. -/
structure Raw (p q : Data X) (C D : Finset X) (r : Data X) : Prop where
  laws : Laws r
  cover : C ∪ D = univ
  square : Square r.part r.grade C D
  root : p.part (C ∩ D)
  left : SameOn p r C
  right : SameOn q r D
  parts : ∀ B, r.part B ↔ B = univ ∨ (B ⊆ C ∧ p.part B) ∨ (B ⊆ D ∧ q.part B)
  formula : ∀ B, r.grade B =
    joint (p.grade (B ∩ (C ∩ D))) (p.grade (B ∩ C)) (q.grade (B ∩ D))

/-- Only the laws of each side are used. They can be given in any
enumeration, including when one side is contained in the other. -/
theorem raw_union (l : Presented p C) (r : Presented q D) (cover : C ∪ D = univ)
    (root : p.part (C ∩ D)) (same : SameOn p q (C ∩ D)) :
    ∃ F, Raw p q C D F := by
  have lc := paste_left l.part same
  have rd := paste_right r.part same
  have sides := of_presented (lc.presented l) (rd.presented r) cover
    ((lc.part _ inter_subset_left).mp root) (Or.inl rfl)
    (fun _ a => a.imp_right fun b => b.imp And.left And.left)
  obtain ⟨F,laws,parts,grades,keep⟩ := sides.union
  have inherited {E : Finset X} (side : E ⊆ C ∨ E ⊆ D) : SameOn (paste p q C D) F E := by
    have sub {B} (b : B ⊆ E) := side.imp (b.trans ·) (b.trans ·)
    refine ⟨fun _ _ => by rw [parts],fun B b => (keep B (sub b)).1.symm,?_⟩
    intro B b x _
    rw [(keep B (sub b)).2]
  refine ⟨F,laws,cover,by rw [parts,grades]; exact sides.square,root,lc.trans (inherited (.inl (Subset.refl _))),
    rd.trans (inherited (.inr (Subset.refl _))),?_,?_⟩
  · intro B; rw [parts]; exact Iff.rfl
  · intro B
    rw [grades,grade,← lc.grade _ (inter_subset_right.trans inter_subset_left),
      ← lc.grade _ inter_subset_right,← rd.grade _ inter_subset_right]

/-- Amalgamate actual admissible enumerations and retain the original
tables on the nose in those same coordinates. -/
theorem of_admissible {m n : ℕ} (f : Fin m ↪ X) (g : Fin n ↪ X)
    (l : Admissible (enumerate p f)) (r : Admissible (enumerate q g))
    (cover : univ.map f ∪ univ.map g = univ)
    (root : p.part (univ.map f ∩ univ.map g))
    (same : SameOn p q (univ.map f ∩ univ.map g)) :
    ∃ F, Raw p q (univ.map f) (univ.map g) F ∧
      enumerate F f = enumerate p f ∧ enumerate F g = enumerate q g := by
  obtain ⟨F,h⟩ := raw_union ⟨m,f,rfl,l.laws⟩ ⟨n,g,rfl,r.laws⟩ cover root same
  exact ⟨F,h,(h.left.enumerate_eq f rfl).symm,(h.right.enumerate_eq g rfl).symm⟩

/-- At any mask where the right trace has the grade of the common
trace, the ordinary formula already has the required left grade. -/
theorem Raw.case_a {F : Data X} (h : Raw p q C D F)
    (eq : q.grade (B ∩ D) = p.grade (B ∩ (C ∩ D))) :
    F.grade B = p.grade (B ∩ C) := by
  have ac : p.grade (B ∩ (C ∩ D)) ≤ p.grade (B ∩ C) := by
    have le := h.laws.mono (B ∩ C) (C ∩ D) ((h.left.part _ inter_subset_left).mp h.root)
    rw [inter_assoc,← inter_assoc C,inter_self] at le
    rw [h.left.grade _ (inter_subset_right.trans inter_subset_left),
      h.left.grade _ inter_subset_right]
    exact le
  rw [h.formula,eq]
  exact (joint_left ac le_rfl).mpr rfl

/-- The exceptional grade change in case (b) already satisfies clause
(ii) on the same raw family of parts, independently of the prescribed row. -/
theorem Raw.final_lifts {F : Data X} (h : Raw p q C D F) {T : Finset X}
    (high : q.grade (T ∩ D) < p.grade (T ∩ C)) (B A : Finset X) (a : F.part A) :
    Lifts F.part (finalGrade F.grade C D T) B A := by
  rw [h.right.grade _ inter_subset_right,h.left.grade _ inter_subset_right] at high
  exact h.square.final_lifts (by rw [h.cover]; exact subset_univ _) high
    (fun K hk _ => h.laws.lifts _ K hk) (fun K hk _ => h.laws.lifts _ K hk) a

end VCSimpler.FO.Unsigned.Union
