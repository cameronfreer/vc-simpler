module

public import VCSimpler.FO.AuxiliaryAllSystemsBranch
public import VCSimpler.FO.AuxiliaryRepaint
public import VCSimpler.FO.AuxiliaryCofinalReduct
public import VCSimpler.FO.AuxiliaryExceptionLimit

/-! # Survival on an arbitrary countable cofinal reduct

Exhaust the prescribed system by finite blocks and schedule every
initial singleton for a test along the path. We enumerate finite sets
of labels, so the construction also applies to a finite or empty system.
The temporary marks used to construct the blocks are replaced by the
balls of the scheduled path on the original carrier.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Finset Construction Survival
open scoped Classical

variable {M X : Type} [lang.Structure M] [DecidableEq X]

namespace Survival

/-- Enumerate finite requests instead of individual points so there is
an enumeration even when the set of points is empty. Delay a cover until
its cardinality fits at the current level. -/
private theorem countableCover [Countable X] (s : Unsigned.System X) :
    ∃ C : ℕ → Finset X, (∀ i, (C i).card ≤ i) ∧
      (∀ i, s.data.part (C i)) ∧ (∀ x, ∃ i, x ∈ C i) ∧ Monotone C := by
  obtain ⟨a,onto⟩ := exists_surjective_nat (Finset X)
  choose cover part sub using s.cover
  let D : ℕ → Finset X := Nat.rec ∅ (fun i U => cover (U ∪ a i))
  have grow : Monotone D := monotone_nat_of_le_succ fun i =>
    subset_union_left.trans (sub (D i ∪ a i))
  have closed (i) : s.data.part (D i) := by
    cases i with
    | zero => exact s.empty
    | succ i => exact part (D i ∪ a i)
  let t (i : ℕ) := Nat.findGreatest (fun j => (D j).card ≤ i) i
  have fits (i) : (D (t i)).card ≤ i :=
    Nat.findGreatest_spec (P := fun j => (D j).card ≤ i) (Nat.zero_le i)
      (show (∅ : Finset X).card ≤ i from Nat.zero_le _)
  have inc : Monotone t := fun _ _ h => Nat.findGreatest_mono (fun _ hj => hj.trans h) h
  refine ⟨D ∘ t,fits,fun i => closed (t i),?_,grow.comp inc⟩
  intro x
  obtain ⟨j,hj⟩ := onto {x}
  let i := max (j+1) (D (j+1)).card
  have le : j+1 ≤ t i := Nat.le_findGreatest (P := fun j => (D j).card ≤ i)
    (le_max_left _ _) (le_max_right _ _)
  exact ⟨i,grow le (sub (D j ∪ a j) (mem_union_right _ (by rw [hj]; exact mem_singleton_self _)))⟩

/-- The block coordinates for a countable label type, with the
transition embeddings fixing the underlying labels. -/
theorem countable_exhaustion [Countable X] (s : Unsigned.System X) :
    ∃ (d : ℕ → ℕ) (B : ∀ i, Fin (d i) ↪ X),
      (∀ i, d i ≤ i+1) ∧ (∀ i, s.data.part (univ.map (B i))) ∧
      (∀ x, ∃ i a, B i a = x) ∧
      (∀ i, ∃ f : UnsignedCode.Embedding (Unsigned.enumerate s.data (B i))
        (Unsigned.enumerate s.data (B (i+1))), ∀ a, B (i+1) (f a) = B i a) := by
  obtain ⟨C,size,closed,all,grow⟩ := countableCover s
  choose B hB using fun i => Unsigned.System.exists_enum (C i)
  have part (i) : s.data.part (univ.map (B i)) := by rw [hB]; exact closed i
  refine ⟨fun i => (C i).card,B,fun i => (size i).trans (Nat.le_succ i),part,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := all x
    rw [← hB] at hi
    obtain ⟨a,_,ha⟩ := mem_map.mp hi
    exact ⟨i,a,ha⟩
  · intro i
    have sub : univ.map (B i) ⊆ univ.map (B (i+1)) := by
      rw [hB,hB]
      exact grow (Nat.le_succ i)
    obtain ⟨g,eq⟩ := Unsigned.Atlas.factor sub
    have old := part i
    rw [← eq] at old ⊢
    rw [s.nested]
    have cl : (Unsigned.enumerate s.data (B (i+1))).part (univ.map g) := by
      change s.data.part ((univ.map g).map (B (i+1)))
      rw [map_map]
      exact old
    exact ⟨UnsignedCode.Embedding.pullback _ g cl,fun _ => rfl⟩

variable [DecidableEq M] {d : ℕ → ℕ}

/-- The evolving images are recorded only to enforce the test on the
singleton due at this stage. -/
private structure Position (L : Laws M) (s : Unsigned.System X)
    (B : ∀ i, Fin (d i) ↪ X) (i : ℕ) where
  z : M
  node : Node i z
  block : PathStep.Block L (i+1) (Unsigned.enumerate s.data (B i))
  current : M → Finset M

private theorem advancePosition {L : Laws M} {s : Unsigned.System X}
    {B : ∀ i, Fin (d i) ↪ X} {i : ℕ} (D : Position L s B i) (x : M)
    (bound : d (i+1) ≤ i+1+1) (closed : s.data.part (univ.map (B (i+1))))
    (inc : ∃ f : UnsignedCode.Embedding (Unsigned.enumerate s.data (B i))
      (Unsigned.enumerate s.data (B (i+1))), ∀ a, B (i+1) (f a) = B i a) :
    ∃ E : Position L s B (i+1), Parent i E.z D.z ∧
      (∀ a, ∃ b, B (i+1) b = B i a ∧ Moves (i+1) E.z (D.block.edge a) (E.block.edge b)) ∧
      (∀ y, Moves (i+1) E.z (D.current x) y → ∃ b, D.block.edge b = D.current x) ∧
      ∀ u y, Moves (i+1) E.z (D.current u) y → E.current u = y := by
  obtain ⟨f,hf⟩ := inc
  obtain ⟨w,F,par,node,mv,check⟩ :=
    D.block.step D.node (D.current x) f (s.admitted _ closed) bound
  let next (u : M) :=
    if h : ∃ y, Moves (i+1) w (D.current u) y then h.choose else ∅
  refine ⟨⟨w,node,F,next⟩,par,fun a => ⟨f a,hf a,mv a⟩,check,?_⟩
  intro u y m
  have h : ∃ y, Moves (i+1) w (D.current u) y := ⟨y,m⟩
  exact (dite_eq_left h).trans (Moves.unique L h.choose_spec m)

/-- Schedule every singleton of the ambient model. The selected path
meets every prescribed point, and each surviving run enters the blocks
by its own scheduled test. -/
private theorem buildSchedule [Countable M] [Countable X] (L : Laws M) (s : Unsigned.System X) :
    ∃ p : ℕ → M, Branch p ∧
      letI := Paint.model (Repaint.balls L p)
      ∃ R : Laws M, MarkedPath p ∧ Nonempty (Scheduled R p s) := by
  let _ : Nonempty M := ⟨L.order.value 0⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat M
  obtain ⟨d,B,bound,closed,exhaust,inc⟩ := countable_exhaustion s
  obtain ⟨z,hz⟩ := L.marks.nonempty 0
  obtain ⟨F⟩ := PathStep.Block.start L (s.admitted _ (closed 0)) (bound 0)
  let start : Position L s B 0 := ⟨z,L.marks.typed _ _ hz,F,fun x => {x}⟩
  let step (i : ℕ) (D : Position L s B i) :=
    advancePosition D (e i) (bound (i+1)) (closed (i+1)) (inc i)
  let t : ∀ i, Position L s B i :=
    Nat.rec (motive := Position L s B) start (fun i D => (step i D).choose)
  let p (i : ℕ) := (t i).z
  have b : Branch p := ⟨fun i => (t i).node,fun i => (step i (t i)).choose_spec.1⟩
  let C := Repaint.balls L p
  have R := Repaint.laws (l := L) b.node b.parent
  have path : @MarkedPath M (Paint.model C) p :=
    @MarkedPath.mk M (Paint.model C) p (fun i => (Paint.marked C _ _).mpr
      ⟨b.node i,.inl rfl⟩) b.parent
  let G := fun i => Repaint.block R (t i).block
  have carry : ∀ i a, ∃ b, B (i+1) b = B i a ∧
      @Moves M (Paint.model C) _ (i+1) _ (p (i+1))
        ((t i).block.edge a) ((t (i+1)).block.edge b) := by
    intro i a
    obtain ⟨v,hv,mv⟩ := (step i (t i)).choose_spec.2.1 a
    exact ⟨v,hv,(Repaint.move (C := C) _ _ _).mpr mv⟩
  have check : ∀ i (a : ℕ → Finset M), a 0 = {e i} →
      (∀ j < i, @Moves M (Paint.model C) _ (j+1) _ (p (j+1)) (a j) (a (j+1))) →
      ∀ y, @Moves M (Paint.model C) _ (i+1) _ (p (i+1)) (a i) y →
        ∃ b, (t i).block.edge b = a i := by
    intro i a first follows y mv
    have agree (j : ℕ) (le : j ≤ i) : (t j).current (e i) = a j := by
      induction j with
      | zero => exact first.symm
      | succ j ih =>
        apply (step j (t j)).choose_spec.2.2.2
        rw [ih (Nat.le_of_succ_le le)]
        exact (Repaint.move _ _ _).mp (follows j le)
    rw [← agree i le_rfl] at mv ⊢
    exact (step i (t i)).choose_spec.2.2.1 y ((Repaint.move _ _ _).mp mv)
  let _ := Paint.model C
  exact ⟨p,b,R,path,⟨Scheduled.ofPath R p s B G exhaust carry e (fun x _ => onto x) check⟩⟩

/-- On any existing countable cofinal model the prescribed system
can be obtained by changing just the mark predicates. -/
theorem repaint_system [Countable M] [Countable X] (L : Laws M) (co : L.order.Cofinal)
    (s : Unsigned.System X) :
    ∃ p : ℕ → M, Branch p ∧
      letI := Paint.model (Repaint.balls L p)
      ∃ (R : Laws M) (c : R.order.Cofinal) (h : MarkedPath p),
        Nonempty (Unsigned.System.Iso (system (l := R) c h) s) := by
  obtain ⟨p,b,R,h,⟨Q⟩⟩ := buildSchedule L s
  have c := Repaint.cofinal (l := L) R co
  let _ := Paint.model (Repaint.balls L p)
  exact ⟨p,b,R,c,h,⟨Q.iso c h⟩⟩

end Survival

namespace Construction

/-- No choice of marks changes even the set of unused elements. -/
theorem Paint.unused_eq (C : ℕ → M → Prop) :
    @Exceptional.unused M (Paint.model C) = Exceptional.unused M := by
  ext x
  exact forall_congr' fun s => not_congr (Paint.sort C s x)

namespace ReductLaws

private theorem balls_eq (L : ReductLaws M) (C : ℕ → M → Prop)
    (R : @Laws M (Paint.model C)) (p : ℕ → M) :
    @Repaint.balls M (Paint.model C) R p = L.branchMarks p := by
  funext i x
  have same : @OrderLaws.value M (Paint.model C) (Repaint.newOrd R) (i+1) =
      L.order.value (i+1) :=
    (L.order.threshold_iff _ _).mp ((Paint.threshold C _ _).mp
      (@OrderLaws.threshold_value M (Paint.model C) (Repaint.newOrd R) _))
  apply propext
  simp only [Repaint.balls,branchMarks,Node,Paint.sort,Remarking.Close]
  rw [show @OrderLaws.value M (Paint.model C) _ (i+1) = L.order.value (i+1) from same]
  rfl

variable [Countable M] [Countable X] [DecidableEq M]

/-- Lemma 3.9 (Survival). On this very reduct, mark the balls about a
branch so that the system of surviving points is isomorphic to the
prescribed countable system. The label type may be empty or finite. -/
theorem realize_system (L : ReductLaws M) (co : L.order.Cofinal) (s : Unsigned.System X) :
    ∃ p : ℕ → M, Branch p ∧
      letI := Paint.model (L.branchMarks p)
      ∃ (R : Laws M) (c : R.order.Cofinal) (h : MarkedPath p),
        Nonempty (Unsigned.System.Iso (system (l := R) c h) s) := by
  obtain ⟨x,hx⟩ := L.populated 0
  obtain ⟨q,b,_⟩ := L.nodes.branch_through L.hasChildren hx
  let C := L.branchMarks q
  have R := L.paint_branch b
  have c := Paint.reduct_cofinal C L co
  have ex := @Survival.repaint_system M X (Paint.model C) _ _ _ _ R c s
  obtain ⟨p,bp,result⟩ := ex
  obtain ⟨nd,par⟩ := bp
  have br : Branch p := ⟨fun i => (Paint.sort C (.nodes i) _).mp (nd i),par⟩
  refine ⟨p,br,?_⟩
  have eq : @Paint.model M (Paint.model C) (@Repaint.balls M (Paint.model C) R p) =
      Paint.model (L.branchMarks p) := by rw [Paint.model_model,L.balls_eq C R]
  rw [← eq]
  exact result

/-- Prescribing the survivor system preserves the chosen unused count.
In fact the marks change none of the underlying named sorts. -/
theorem realize_system_unused (L : ReductLaws M) (co : L.order.Cofinal) (s : Unsigned.System X) :
    ∃ C : ℕ → M → Prop, (@Exceptional.unused M (Paint.model C)).encard =
      (Exceptional.unused M).encard ∧
      letI := Paint.model C
      ∃ (R : Laws M) (c : R.order.Cofinal) (p : ℕ → M) (h : MarkedPath p),
        Nonempty (Unsigned.System.Iso (system (l := R) c h) s) := by
  obtain ⟨p,_,R,c,h,iso⟩ := L.realize_system co s
  exact ⟨L.branchMarks p,congrArg Set.encard (Paint.unused_eq _),R,c,p,h,iso⟩

end ReductLaws
end Construction
end VCSimpler.FO.Auxiliary
