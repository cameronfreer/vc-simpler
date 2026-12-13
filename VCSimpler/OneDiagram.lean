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

/-- The order pattern can occur on the other side. The predicate extra
lets the ith match realize the first i demands of any prescribed list. -/
theorem profile_half_graph {T : Type*} (up : ∀ x y : X, ∃ z, x ≤ z ∧ y ≤ z)
    (sees : T → X → Prop) (extra : ℕ → T → Prop)
    (matchAll : ∀ n (xs : List X), ∃ t, extra n t ∧ ∀ x ∈ xs, sees t x)
    (stops : ∀ t, ∃ x, ∀ y, x ≤ y → ¬sees t y) (v : ℕ → X) :
    ∃ (t : ℕ → T) (x : ℕ → X), StrictMono x ∧ (∀ i, v i ≤ x i) ∧
      (∀ i, extra i (t i)) ∧ (∀ i j, sees (t i) (x j) ↔ j ≤ i) := by
  choose take ht using matchAll
  have step (n : ℕ) (x : X) (t : T) :
      ∃ w, v n ≤ w ∧ x ≤ w ∧ ∀ z, w ≤ z → ¬sees t z := by
    obtain ⟨u,hu⟩ := stops t
    obtain ⟨y,hv,hx⟩ := up (v n) x
    obtain ⟨w,hw,e⟩ := up y u
    exact ⟨w,hv.trans hw,hx.trans hw,fun z le => hu z (e.trans le)⟩
  choose next spec using step
  let add (p : X × List X) := p.1 :: p.2
  let b : ℕ → X × List X :=
    Nat.rec (v 0, []) (fun i p => (next (i+1) p.1 (take i (add p)), add p))
  let x (i : ℕ) := (b i).1
  let t (i : ℕ) := take i (add (b i))
  have after (i : ℕ) : v (i+1) ≤ x (i+1) ∧ x i ≤ x (i+1) ∧
      ∀ z, x (i+1) ≤ z → ¬sees (t i) z := spec (i+1) (x i) (t i)
  have saved {i j : ℕ} (le : j ≤ i) : x j ∈ add (b i) := by
    induction le with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  have yes {i j : ℕ} (le : j ≤ i) : sees (t i) (x j) :=
    (ht i (add (b i))).2 _ (saved le)
  have xm : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact lt_of_le_not_ge (after i).2.1
      (fun back => (after i).2.2 _ back (yes le_rfl))
  refine ⟨t,x,xm,?_,fun i => (ht i _).1,?_⟩
  · rintro (_ | i)
    · exact le_rfl
    · exact (after i).1
  · intro i j
    refine ⟨fun e => ?_,yes⟩
    by_contra bad
    exact (after i).2.2 _ (xm.monotone (Nat.lt_of_not_ge bad)) e

/-- Each match provides a single diagram covering all its columns.
Either a fixed diagram witnesses the cut on the first side or the
individual matches on the second side realize the order pattern. -/
theorem diagram_or_profiles {T : Type*} (up : ∀ x y : X, ∃ z, x ≤ z ∧ y ≤ z)
    (sees : T → X → Prop) (extra : ℕ → T → Prop)
    (matchAll : ∀ n (xs : List X), ∃ t, extra n t ∧ ∀ x ∈ xs, sees t x)
    (hit : S → C → X → Prop)
    (lift : ∀ t, ∃ s, ∀ x, sees t x → ∃ c y, x ≤ y ∧ hit s c y)
    (stops : ∀ s c, ∃ x, ∀ y, x ≤ y → ¬hit s c y) (v : ℕ → X) :
    (∃ (s : S) (a : ℕ → C) (x : ℕ → X), StrictMono x ∧ (∀ i, v i ≤ x i) ∧
      (∀ i, hit s (a i) (x i)) ∧
      (∀ i j, (∃ y, x j ≤ y ∧ hit s (a i) y) ↔ j ≤ i)) ∨
    (∃ (t : ℕ → T) (x : ℕ → X), StrictMono x ∧ (∀ i, v i ≤ x i) ∧
      (∀ i, extra i (t i)) ∧ (∀ i j, sees (t i) (x j) ↔ j ≤ i)) := by
  by_cases h : ∃ s, ∀ x, ∃ c y, x ≤ y ∧ hit s c y
  · obtain ⟨s,cof⟩ := h
    exact .inl ⟨s,raw_half_graph up _ cof (stops s) v⟩
  right
  refine profile_half_graph up sees extra matchAll ?_ v
  intro t
  obtain ⟨s,e⟩ := lift t
  obtain ⟨x,hx⟩ := not_forall.mp (fun a => h ⟨s,a⟩)
  refine ⟨x,fun y le hy => ?_⟩
  obtain ⟨c,z,u,w⟩ := e y hy
  exact hx ⟨c,z,le.trans u,w⟩

end VCSimpler.Cuts
