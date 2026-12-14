module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Basic

/-! # Simultaneous survival with moving parameters

States are tuples of marks. A move acts also on a countable set of names
for bounds. A bound for a direct limit can first show up at any stage.
The criterion tests sets of states, with no finiteness of orbit counts.
-/

@[expose] public section

namespace VCSimpler.Returns

variable {A Y : Type*} (R : A → A → (Y → Y) → Prop) (C : A → Y → Prop)

/-- A name can be chosen on a tail of every path and transported forever. -/
def AllPaths : Prop :=
  ∀ (a : ℕ → A) (f : ℕ → Y → Y), (∀ n, R (a n) (a (n+1)) (f n)) →
    ∃ (k : ℕ) (u : ℕ → Y), ∀ n ≥ k, C (a n) (u n) ∧ u (n+1) = f n (u n)

/-- At a sink the universal condition is vacuous. -/
def Elimination : Prop :=
  ∀ D : Set A, D.Nonempty → ∃ a ∈ D, ∃ y, ∀ b ∈ D, ∀ f, R a b f →
    C a y ∧ C b (f y)

/-- Inductive version. A failed proposal must move to an already justified state. -/
inductive Secured : A → Prop
  | intro (a : A) (y : Y)
      (smaller : ∀ b f, R a b f → ¬ (C a y ∧ C b (f y)) → Secured b) : Secured a

theorem secured_iff : (∀ a, Secured R C a) ↔ Elimination R C := by
  constructor
  · intro h D ne
    obtain ⟨a,ha⟩ := ne
    induction h a with
    | intro a y _ ih =>
      by_cases good : ∀ b ∈ D, ∀ f, R a b f → C a y ∧ C b (f y)
      · exact ⟨a,ha,y,good⟩
      obtain ⟨b,bad⟩ := not_forall.mp good
      obtain ⟨f,bad'⟩ := not_forall.mp (not_imp.mp bad).2
      exact ih b f (not_imp.mp bad').1 (not_imp.mp bad').2 (not_imp.mp bad).1
  · intro h a
    by_contra bad
    obtain ⟨b,hb,y,p⟩ := h {b | ¬Secured R C b} ⟨a,bad⟩
    apply hb
    refine .intro b y ?_
    intro d f e lost
    by_contra hd
    exact lost (p d hd f e)

/-- Scheduling one transported name per step suffices, even if a failed
name might later become a candidate again. -/
theorem eliminate (enum : ℕ → Y) (onto : Function.Surjective enum)
    (good : AllPaths R C) : Elimination R C := by
  intro D ne
  by_contra fail
  have kill (a : D) (y : Y) : ∃ b : D, ∃ f, R a b f ∧ ¬(C a y ∧ C b (f y)) := by
    by_contra h
    refine fail ⟨a,a.property,y,?_⟩
    intro b hb f e
    by_contra bad
    exact h ⟨⟨b,hb⟩,f,e,bad⟩
  choose next move spec using kill
  let State := D × (ℕ → Y → Y)
  let ask (n : ℕ) (p : State) := p.2 n.unpair.1 (enum n.unpair.2)
  let run : ℕ → State := Nat.rec (⟨ne.choose,ne.choose_spec⟩,fun _ => id)
    (fun n p => (next p.1 (ask n p), fun i =>
      if i ≤ n then move p.1 (ask n p) ∘ p.2 i else id))
  let a (n : ℕ) := (run n).1.val
  let f (n : ℕ) := move (run n).1 (ask n (run n))
  have step (n : ℕ) : R (a n) (a (n+1)) (f n) :=
    (spec (run n).1 (ask n (run n))).1
  obtain ⟨k,u,h⟩ := good a f step
  have track (n : ℕ) (hn : k ≤ n) : (run n).2 k (u k) = u n := by
    induction hn with
    | refl =>
      cases k with
      | zero => rfl
      | succ k => simp [run, Nat.not_succ_le_self]
    | @step n le ih =>
      change (if k ≤ n then f n ∘ (run n).2 k else id) (u k) = _
      rw [ite_eq_left (show k ≤ n from le),Function.comp_apply,ih]
      exact (h _ le).2.symm
  obtain ⟨m,hm⟩ := onto (u k)
  let n := Nat.pair k m
  have le : k ≤ n := Nat.left_le_pair k m
  have eq : ask n (run n) = u n := by
    unfold ask
    rw [show n.unpair = (k,m) from Nat.unpair_pair k m]
    exact (congrArg ((run n).2 k) hm).trans (track n le)
  have bad : ¬(C (a n) (ask n (run n)) ∧ C (a (n+1)) (f n (ask n (run n)))) :=
    (spec (run n).1 (ask n (run n))).2
  rw [eq,← (h n le).2] at bad
  exact bad ⟨(h n le).1,(h _ (Nat.le_succ_of_le le)).1⟩

def Composes : Prop :=
  ∀ {a b c f g}, R a b f → R b c g → R a c (g ∘ f)

/-- All composites from one selected visit are internal moves. -/
theorem allPaths (comp : Composes R) (h : Elimination R C) : AllPaths R C := by
  intro a f steps
  obtain ⟨_,⟨k,rfl⟩,y,keep⟩ := h (Set.range a) (Set.range_nonempty a)
  let t : ℕ → Y → Y := Nat.rec id (fun n p => if k ≤ n then f n ∘ p else id)
  have start : t k = id := by cases k <;> simp [t]
  have reach (n : ℕ) (le : k ≤ n) : R (a k) (a (n+1)) (t (n+1)) := by
    induction le with
    | refl =>
      change R _ _ (if k ≤ k then f k ∘ t k else id)
      rw [ite_eq_left le_rfl,start,Function.comp_id]
      exact steps k
    | @step n hn ih =>
      change R _ _ (if k ≤ n+1 then f (n+1) ∘ t (n+1) else id)
      rw [ite_eq_left (Nat.le_succ_of_le hn)]
      exact comp ih (steps _)
  refine ⟨k,fun n => t n y,?_⟩
  intro n le
  constructor
  · induction le with
    | refl =>
      change C (a k) (t k y)
      rw [start]
      exact (keep _ (Set.mem_range_self _) _ (steps k)).1
    | step hn _ => exact (keep _ (Set.mem_range_self _) _ (reach _ hn)).2
  · change (if k ≤ n then f n ∘ t n else id) y = _
    rw [ite_eq_left le]
    rfl

theorem word_criterion (enum : ℕ → Y) (onto : Function.Surjective enum)
    (comp : Composes R) : AllPaths R C ↔ ∀ a, Secured R C a :=
  Iff.trans ⟨eliminate R C enum onto,allPaths R C comp⟩ (secured_iff R C).symm

end VCSimpler.Returns
