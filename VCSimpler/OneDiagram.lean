module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Monotone.Basic

/-! # One diagram witnessing a cut

The projections of finitely many diagrams together meet every upper cone.
A single one suffices. The resulting half graph uses that one diagram even
before closing rows downwards in the first order. -/

@[expose] public section

namespace VCSimpler.Cuts

open Set

variable {X C S : Type*} [Preorder X]

/-- A finite cover by projections needs only one cofinal projection.
The order on the columns need only be directed. -/
theorem one_diagram [Nonempty X] (up : ∀ x y : X, ∃ z, x ≤ z ∧ y ≤ z)
    (hit : S → C → X → Prop) {F : Set S} (fin : F.Finite)
    (cover : ∀ x, ∃ s ∈ F, ∃ c y, x ≤ y ∧ hit s c y) :
    ∃ s ∈ F, ∀ x, ∃ c y, x ≤ y ∧ hit s c y := by
  induction F, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨_,bad,_⟩ := cover x
    exact bad.elim
  | @insert a F _ _ ih =>
    by_cases h : ∀ x, ∃ c y, x ≤ y ∧ hit a c y
    · exact ⟨a, mem_insert _ _, h⟩
    obtain ⟨x,hx⟩ := not_forall.mp h
    have rest (y : X) : ∃ s ∈ F, ∃ c z, y ≤ z ∧ hit s c z := by
      obtain ⟨z,u,v⟩ := up x y
      obtain ⟨s,hs,c,w,le,p⟩ := cover z
      rcases mem_insert_iff.mp hs with rfl | hs
      · exact (hx ⟨c,w,u.trans le,p⟩).elim
      · exact ⟨s,hs,c,w,v.trans le,p⟩
    obtain ⟨s,hs,e⟩ := ih rest
    exact ⟨s,mem_insert_of_mem _ hs,e⟩

/-- Each new column is itself a positive witness for its row and lies
beyond all previous rows. No order on the row indices is required. -/
theorem raw_half_graph (up : ∀ x y : X, ∃ z, x ≤ z ∧ y ≤ z)
    (hit : C → X → Prop) (many : ∀ x, ∃ c y, x ≤ y ∧ hit c y)
    (stops : ∀ c, ∃ x, ∀ y, x ≤ y → ¬hit c y) (v : ℕ → X) :
    ∃ (a : ℕ → C) (x : ℕ → X), StrictMono x ∧ (∀ i, v i ≤ x i) ∧
      (∀ i, hit (a i) (x i)) ∧
      (∀ i j, (∃ y, x j ≤ y ∧ hit (a i) y) ↔ j ≤ i) := by
  choose c y h using many
  have step (n : ℕ) (b : X) :
      ∃ w, v n ≤ w ∧ y b ≤ w ∧ ∀ z, w ≤ z → ¬hit (c b) z := by
    obtain ⟨u,hu⟩ := stops (c b)
    obtain ⟨t,hv,hy⟩ := up (v n) (y b)
    obtain ⟨w,hw,e⟩ := up t u
    exact ⟨w,hv.trans hw,hy.trans hw,fun z le => hu z (e.trans le)⟩
  choose next spec using step
  let b : ℕ → X := Nat.rec (v 0) (fun i p => next (i+1) p)
  have after (i : ℕ) : y (b i) ≤ b (i+1) ∧ ∀ z, b (i+1) ≤ z → ¬hit (c (b i)) z :=
    (spec (i+1) (b i)).2
  have xm : StrictMono (fun i => y (b i)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have e := (h (b (i+1))).1
    exact lt_of_le_not_ge ((after i).1.trans e)
      (fun back => (after i).2 _ (e.trans back) (h (b i)).2)
  refine ⟨fun i => c (b i),fun i => y (b i),xm,?_,fun i => (h (b i)).2,?_⟩
  · intro i
    apply le_trans _ (h (b i)).1
    cases i with
    | zero => exact le_rfl
    | succ j => exact (spec (j+1) (b j)).1
  · intro i j
    constructor
    · rintro ⟨z,le,hit'⟩
      by_contra bad
      have e := xm.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge bad))
      exact (after i).2 z ((h (b (i+1))).1.trans (e.trans le)) hit'
    · exact fun le => ⟨_,xm.monotone le,(h (b i)).2⟩

end VCSimpler.Cuts
