module

public import VCSimpler.FO.SupportGradeCore

/-! # Support grades for the continuum construction

Public entry point for the finite-ideal grade, the active subideal, and
the reduction and lifting lemmas. On an auxiliary ideal `tests` lets us
reuse the existing schedule API without retaining that ideal as a part.

* `grade_eq`, `grade_eq_iff`, `Coherent.grade_bound`: the formula and its bounds.
* `Coherent.grade_insert_left_iff`, `Coherent.grade_insert_right_iff`,
  `Coherent.grade_insert_strict`: adjoining a final cell.
* `Ready.lifts_tests`, `Ready.lifts`: clause (ii) on auxiliary and retained ideals.
* `Coherent.legal_of_cells`: after checking the cap, all threshold tests
  follow from the schedules on the individual cells.
* `grade_ext`, `Coherent.withRows`, `Ready.laws`: locality and block assembly.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportGrade.Diagram
open Finset UnsignedCode

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  (D : Diagram ι X) {I P Q : Finset ι} {i j : ι} {A B W : Finset X}

/-- Tests internal to one of the cells of an ideal. These are auxiliary
tests only, not additional parts in the final block. -/
def tests (I : Finset ι) (A : Finset X) : Prop :=
  D.data.part A ∧ ∃ j ∈ I, A ⊆ D.cell j

variable {D} {E R : Finset X} {row : Finset X → ℕ → Finset X} {r : ℕ → Finset X}

theorem Coherent.tests_closed (h : D.Coherent) (I : Finset ι) :
    InterClosed (D.tests I) := by
  rintro A E ⟨a,j,hj,small⟩ e
  exact ⟨h.closed a e.1,j,hj,inter_subset_left.trans small⟩

theorem Coherent.change_tests (h : D.Coherent) (hi : D.Ideal I) :
    Change (D.tests I) (D.grade I) B W ↔ D.Sim I B W := by
  constructor
  · intro ch
    refine ⟨ch.1,fun j hj => ?_⟩
    have cj := (h.pieces j).part
    have t := ch.restrict (h.tests_closed I) (A := D.cell j) ⟨cj,j,hj,Subset.refl _⟩
    apply (h.change_cell_iff hi hj inter_subset_right).mp
    exact t.restore inter_subset_right (fun _ e => ⟨h.closed cj e,j,hj,inter_subset_left⟩)
  intro s
  refine ⟨s.sub,fun A E a e ae eq fix => ?_⟩
  obtain ⟨j,hj,sub⟩ := e.2
  have t := ((h.change_cell_iff hi hj inter_subset_right).mpr (s.onCell hj)).2 a.1 e.1 ae
  simp only [inter_assoc,inter_eq_right.mpr sub,inter_eq_right.mpr (ae.trans sub)] at t
  exact t eq fix

/-- On a mask lying inside a subideal, the simultaneous changes agree
in both directions, even if later cells cut the subideal in nonparts. -/
theorem Ready.sim_subideal_iff (h : D.Ready) (hi : D.Ideal I) (hq : D.Ideal Q)
    (sub : Q ⊆ I) (b : B ⊆ D.carrier Q) :
    D.Sim I B W ↔ D.Sim Q B W := by
  refine ⟨fun s => s.mono sub,fun s => ?_⟩
  obtain ⟨T,st,tw,_⟩ := h.lift_ideal (B := B) (R := W) hq hi sub
    (by rw [inter_eq_left.mpr b]; exact s)
  rw [inter_eq_left.mpr (b.trans (D.carrier_mono sub))] at st
  rw [inter_eq_left.mpr (st.sub.trans b)] at tw
  exact tw ▸ st

/-- Clause (ii) on arbitrary ideals applies to a subideal even if it is
absent from the auxiliary test predicate. -/
theorem Ready.lifts_subideal (h : D.Ready) (hi : D.Ideal I) (hq : D.Ideal Q)
    (sub : Q ⊆ I) (b : B ⊆ D.carrier I) :
    Lifts (D.tests I) (D.grade I) B (D.carrier Q) := by
  intro R req
  have s := (h.coherent.change_tests hi).mp req
  obtain ⟨W,sw,tw,gw⟩ := h.lift_ideal hq hi sub (s.mono sub)
  rw [inter_eq_left.mpr b] at sw
  exact ⟨W,(h.coherent.change_tests hi).mpr sw,tw,gw.trans
    (D.grade_of_subset hq hi sub (req.1.trans inter_subset_right)).symm⟩

theorem Ready.lifts_tests (h : D.Ready) (hi : D.Ideal I) (b : B ⊆ D.carrier I)
    (a : D.data.part A) (loc : D.Located I A) :
    Lifts (D.tests I) (D.grade I) B A := by
  rcases loc with ⟨j,hj,small⟩ | ⟨Q,hq,qi,rfl⟩
  · intro R req
    have s := (h.coherent.change_tests hi).mp req
    have c := s.onCell hj
    rw [inter_eq_left.mpr (inter_subset_right.trans small),
      inter_eq_left.mpr (req.1.trans (inter_subset_right.trans small))] at c
    obtain ⟨W,sw,tw,gw⟩ := h.lift_internal hi hj a small c
    rw [inter_eq_left.mpr b] at sw
    exact ⟨W,(h.coherent.change_tests hi).mpr sw,tw,gw.trans
      (h.coherent.grade_cell hi hj (req.1.trans (inter_subset_right.trans small))).symm⟩
  exact h.lifts_subideal hi hq qi b

/-- Legality with simultaneous reductions transfers to the retained block. -/
theorem Coherent.legal_iff (h : D.Coherent) (hi : D.Retained I) (b : B ⊆ D.carrier I) :
    Legal D.data.part (D.grade I) row B r ↔ Legal (D.tests I) (D.grade I) row B r := by
  refine ⟨fun l => l.forget (fun _ e => e.1),fun l => ?_⟩
  refine ⟨l.positive,l.nested,l.cap,
    (h.change_iff hi b).mpr ((h.change_tests hi.ideal).mp l.start),fun t ht => ?_⟩
  have sub : r t ⊆ B := by
    have s := l.subset (Nat.zero_le t)
    rwa [l.positive 0 (by decide)] at s
  exact (h.change_iff hi (sub.trans b)).mpr ((h.change_tests hi.ideal).mp (l.step t ht))

/-- The same schedule viewed on a smaller ideal containing its entire
mask. No condition on the values of the row outside that mask is needed. -/
theorem Ready.legal_subideal_iff (h : D.Ready) (hi : D.Ideal I) (hq : D.Ideal Q)
    (sub : Q ⊆ I) (b : B ⊆ D.carrier Q) :
    Legal (D.tests I) (D.grade I) row B r ↔ Legal (D.tests Q) (D.grade Q) row B r := by
  have change (U V : Finset X) (u : U ⊆ B) :
      Change (D.tests I) (D.grade I) U V ↔ Change (D.tests Q) (D.grade Q) U V :=
    (h.coherent.change_tests hi).trans
      ((h.sim_subideal_iff hi hq sub (u.trans b)).trans (h.coherent.change_tests hq).symm)
  have eq := D.grade_of_subset hq hi sub b
  constructor
  · intro l
    refine ⟨l.positive,l.nested,by rw [← eq]; exact l.cap,?_,fun t ht => ?_⟩
    · rw [← eq]; exact (change _ _ (Subset.refl _)).mp l.start
    have s := l.subset (Nat.zero_le t)
    rw [l.positive 0 (by decide)] at s
    exact (change _ _ s).mp (l.step t (eq.le.trans ht))
  · intro l
    refine ⟨l.positive,l.nested,by rw [eq]; exact l.cap,?_,fun t ht => ?_⟩
    · rw [eq]; exact (change _ _ (Subset.refl _)).mpr l.start
    have s := l.subset (Nat.zero_le t)
    rw [l.positive 0 (by decide)] at s
    exact (change _ _ s).mpr (l.step t (eq.ge.trans ht))

/-- The global cap is the only extra schedule test once the restrictions
to the individual cells are legal. This also applies to a proposed row. -/
theorem Coherent.legal_of_cells (h : D.Coherent) (hi : D.Ideal I)
    (b : B ⊆ D.carrier I) (inside : ∀ t, r t ⊆ D.carrier I)
    (cap : Permitted (D.grade I) row B r)
    (localL : ∀ j ∈ I, Legal D.data.part D.data.grade D.data.cuts
      (B ∩ D.cell j) (fun t => r t ∩ D.cell j)) :
    Legal (D.tests I) (D.grade I) row B r := by
  have pos (t : ℕ) (ht : t ≤ 1) : r t = B := by
    have tr (j) (hj : j ∈ I) : r t ∩ D.cell j = B ∩ D.cell j := (localL j hj).positive t ht
    refine Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨j,hj,xj⟩ := mem_biUnion.mp (inside t hx)
      exact (mem_inter.mp ((tr j hj) ▸ (mem_inter.mpr ⟨hx,xj⟩ : x ∈ r t ∩ D.cell j) :
        x ∈ B ∩ D.cell j)).1
    · intro x hx
      obtain ⟨j,hj,xj⟩ := mem_biUnion.mp (b hx)
      have hx' := (mem_inter.mpr ⟨hx,xj⟩ : x ∈ B ∩ D.cell j)
      rw [← tr j hj] at hx'
      exact (mem_inter.mp hx').1
  have nested (t : ℕ) : r (t+1) ⊆ r t := by
    intro x hx
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp (inside _ hx)
    exact (mem_inter.mp ((localL j hj).nested t (mem_inter.mpr ⟨hx,xj⟩))).1
  have sub (t : ℕ) : r t ⊆ B := by
    induction t with
    | zero => rw [pos _ (by decide)]
    | succ t ih => exact (nested t).trans ih
  refine ⟨pos,nested,cap,(h.change_tests hi).mpr ⟨sub _,?_⟩,fun t ht =>
    (h.change_tests hi).mpr ⟨nested t,fun j hj =>
      (localL j hj).step t ((h.d_le_grade hi hj B).trans ht)⟩⟩
  intro j hj
  have reach (t : ℕ) (le : D.d B j ≤ t) :
      Change D.data.part D.data.grade (B ∩ D.cell j) (r t ∩ D.cell j) := by
    induction le with
    | refl => exact (localL j hj).start
    | step le ih => exact ih.trans ((localL j hj).step _ le)
  exact reach _ (h.d_le_grade hi hj B)

/-- Locality across two diagrams on the same point coordinates. On the
common ideal it suffices to agree on the cells, their strict predecessors
and the numerical data *inside* each cell. -/
theorem grade_ext {F : Diagram ι X} (hi : D.Ideal I)
    (pred : ∀ j ∈ I, D.pred j = F.pred j)
    (cells : ∀ j ∈ I, D.cell j = F.cell j)
    (localG : ∀ j ∈ I, ∀ U ⊆ D.cell j, D.data.grade U = F.data.grade U)
    (B : Finset X) : D.grade I B = F.grade I B := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have fi : F.Ideal I := by
      intro j hj
      rw [← pred j hj]
      exact hi hj
    have roots (j) (hj : j ∈ I) : D.root j = F.root j := by
      have old : D.carrier (D.pred j) = F.carrier (F.pred j) :=
        biUnion_congr (pred j hj) (fun i ip => cells i (hi hj ip))
      rw [root,root,cells j hj,old]
    have da (j) (hj : j ∈ I) : D.d B j = F.d B j ∧ D.a B j = F.a B j := by
      unfold d a
      rw [localG j hj _ inter_subset_right,
        localG j hj _ (inter_subset_right.trans (D.root_sub_cell j)), cells j hj,roots j hj]
      exact ⟨rfl,rfl⟩
    have act : D.active I B = F.active I B := by
      ext j
      simp only [mem_active]
      exact and_congr_right fun hj => by rw [(da j hj).1,(da j hj).2]
    rw [D.grade_eq hi,F.grade_eq fi,act]
    refine Finset.sup_congr rfl fun j aj => ?_
    have hj := (F.mem_active.mp aj).1
    have prior := ih (D.pred j) ⟨hi hj,fun rev => D.irrefl j (rev hj)⟩ (D.ideal_pred j)
      (fun i ip => pred i (hi hj ip)) (fun i ip => cells i (hi hj ip))
      (fun i ip => localG i (hi hj ip))
    unfold term principal
    rw [prior,pred j hj,(da j hj).1,(da j hj).2,act]

/-- Assemble an unsigned table from new rows and the grade computed here.
The inherited table is used for the part predicate. -/
def Coherent.withRows (h : D.Coherent) (hi : D.Ideal I)
    (values : Finset X → X → ℕ)
    (pos : ∀ {B x}, x ∈ B → 0 < values B x)
    (le : ∀ {B x}, x ∈ B → values B x ≤ D.grade I B)
    (outside : ∀ {B x}, x ∉ B → values B x = 0) : Data X where
  part := D.data.part
  grade := D.grade I
  row := values
  empty := D.grade_empty hi
  bound := h.grade_le_card hi
  positive := pos
  le := le
  outside := outside

/-- Integration with `UnsignedCode.Laws`. Only the two row obligations
remain for a table with the computed grade and retained parts. The
agreement obligation can be checked entirely on threshold sets. -/
theorem Ready.laws [Fintype X] (h : D.Ready) (hi : D.Retained I)
    (cover : D.carrier I = univ) (p : Data X)
    (parts : p.part = D.data.part) (grades : p.grade = D.grade I)
    (legal : ∀ B A, D.data.part A → Legal (D.tests I) (D.grade I) p.cuts (B ∩ A)
      (fun t => p.cuts B t ∩ A))
    (agree : ∀ B A, D.data.part A → D.grade I (B ∩ A) = D.grade I B →
      ∀ t, p.cuts B t ∩ A = p.cuts (B ∩ A) t) :
    Laws p := by
  have inside (B : Finset X) : B ⊆ D.carrier I := by rw [cover]; exact subset_univ _
  have cell (x : X) : ∃ j ∈ I, x ∈ D.cell j :=
    mem_biUnion.mp (show x ∈ D.carrier I by rw [cover]; exact mem_univ x)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [parts]
    by_cases ne : I.Nonempty
    · obtain ⟨j,_⟩ := ne
      obtain ⟨_,f,_,law⟩ := h.pieces j
      have empty : D.data.part (Finset.map f ∅) := law.empty
      simpa using empty
    have whole := hi.part
    rwa [not_nonempty_iff_eq_empty.mp ne,D.carrier_empty] at whole
  · rw [parts,← cover]; exact hi.part
  · intro x
    obtain ⟨j,_,xj⟩ := cell x
    rw [parts]; exact (h.pieces j).single xj
  · rw [parts]; exact h.closed
  · rw [parts,grades]
    exact fun B A a => h.coherent.mono_located hi.ideal a (hi.located a (inside A)) B
  · rw [parts,grades]
    exact fun B A a => (h.coherent.legal_iff hi (inside _)).mpr (legal B A a)
  · rw [parts,grades]
    intro B A a e x hx
    have test (t : ℕ) : t ≤ p.row B x ↔ t ≤ p.row (B ∩ A) x := by
      have eq := congrArg (fun U => x ∈ U) (agree B A a e t)
      simpa [Data.cuts,(mem_inter.mp hx).1,(mem_inter.mp hx).2] using eq
    exact le_antisymm ((test _).mp le_rfl) ((test _).mpr le_rfl)
  · rw [parts,grades]
    exact fun B _ a => h.lifts hi (inside B) a

end VCSimpler.FO.Unsigned.SupportGrade.Diagram
