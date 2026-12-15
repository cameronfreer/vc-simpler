module

public import VCSimpler.FO.TriangleLimit
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List

/-! # A countable construction with all permitted finite rows

At step n we may alter the two rows for the nth pair of tips. All earlier
incidences are permanent. Only the coordinates below n matter to the request.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame

variable {X : Type}

abbrev Row := Finset Dot × Finset Dot

def Lists (R : SimpleGraph Dot) (n : ℕ) (r : Row) : Prop :=
  ∀ a : Dot, a.1 < n → (R.Adj (n,false) a ↔ a ∈ r.1) ∧ (R.Adj (n,true) a ↔ a ∈ r.2)

/-- The role of the row numbers is purely to schedule the requests. -/
theorem schedule [Countable X] [Nonempty X] :
    ∃ (o : ℕ → X) (r : ℕ → Row), Rich o ∧
      ∀ x s m, ∃ n, m ≤ n ∧ o n = x ∧ r n = s := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (X × Row)
  let o (n : ℕ) := (f (Nat.unpair n).1).1
  let r (n : ℕ) := (f (Nat.unpair n).1).2
  have all (x : X) (s : Row) (m : ℕ) : ∃ n, m ≤ n ∧ o n = x ∧ r n = s := by
    obtain ⟨j,hj⟩ := hf (x,s)
    exact ⟨Nat.pair j m, Nat.right_le_pair _ _, by simp [o,hj], by simp [r,hj]⟩
  refine ⟨o,r,?_,all⟩
  intro x m
  obtain ⟨n,hn,eq,_⟩ := all x (∅,∅) m
  exact ⟨n,hn,eq⟩

variable {o : ℕ → X} {P : Tests (Vertex X)}

/-- Read each adjacency as soon as both endpoints have appeared. -/
def limitGraph (A : ℕ → SimpleGraph Dot) : SimpleGraph Dot where
  Adj a b := (A (max a.1 b.1 + 1)).Adj a b
  symm := ⟨fun a b e => by rw [max_comm]; exact e.symm⟩
  loopless := ⟨fun _ => SimpleGraph.irrefl _⟩

/-- A construction need only meet a row when it is compatible with the
previous pairs. This applies to both the abstract and the effective recursion. -/
theorem limitGraph_spec (rich : Rich o) (r : ℕ → Row) (A : ℕ → SimpleGraph Dot)
    (valid : ∀ n, Valid o P (A n))
    (step : ∀ n, Agree (A (n+1)) (A n) n ∧
      ((∃ S, Valid o P S ∧ Agree S (A n) n ∧ Lists S n (r n)) → Lists (A (n+1)) n (r n))) :
    Valid o P (limitGraph A) ∧ ∀ n, ∃ R, Valid o P R ∧ Agree R (limitGraph A) n ∧
      ((∃ S, Valid o P S ∧ Agree S R n ∧ Lists S n (r n)) → Lists (limitGraph A) n (r n)) := by
  have stable {m n} (h : m ≤ n) : Agree (A n) (A m) m := by
    intro a b ha hb
    induction n, h using Nat.le_induction with
    | base => exact Iff.rfl
    | succ n le ih => exact ((step n).1 a b (ha.trans_le le) (hb.trans_le le)).trans ih
  have eq (n) : Agree (A n) (limitGraph A) n := fun a b ha hb =>
    stable (show max a.1 b.1 + 1 ≤ n by omega) a b (by omega) (by omega)
  refine ⟨valid_of_approx rich (fun n => ⟨A n,valid n,eq n⟩),
    fun n => ⟨A n,valid n,eq n,?_⟩⟩
  intro req a ha
  obtain ⟨x,y⟩ := (step n).2 req a ha
  exact ⟨(eq (n+1) (n,false) a (Nat.lt_succ_self _) (by omega)).symm.trans x,
    (eq (n+1) (n,true) a (Nat.lt_succ_self _) (by omega)).symm.trans y⟩

theorem build (rich : Rich o) (r : ℕ → Row) (init : ∃ R, Valid o P R) :
    ∃ L, Valid o P L ∧ ∀ n, ∃ R, Valid o P R ∧ Agree R L n ∧
      ((∃ S, Valid o P S ∧ Agree S R n ∧ Lists S n (r n)) → Lists L n (r n)) := by
  classical
  let Good := {R : SimpleGraph Dot // Valid o P R}
  let next (n : ℕ) (g : Good) : Good :=
    if h : ∃ S : Good, Agree S.val g.val n ∧ Lists S.val n (r n) then h.choose else g
  let stages : ℕ → Good := Nat.rec ⟨init.choose,init.choose_spec⟩ next
  let A (n : ℕ) := (stages n).val
  have step (n) : Agree (A (n+1)) (A n) n ∧
      ((∃ S, Valid o P S ∧ Agree S (A n) n ∧ Lists S n (r n)) → Lists (A (n+1)) n (r n)) := by
    change Agree (next n (stages n)).val (A n) n ∧ (_ → Lists (next n (stages n)).val n (r n))
    unfold next
    split
    · rename_i h
      exact ⟨h.choose_spec.1, fun _ => h.choose_spec.2⟩
    · rename_i h
      refine ⟨fun _ _ _ _ => Iff.rfl, ?_⟩
      rintro ⟨S,hS,eq,w⟩
      exact (h ⟨⟨S,hS⟩,eq,w⟩).elim
  exact ⟨_, limitGraph_spec rich r A (fun n => (stages n).property) step⟩

end VCSimpler.FO.TriangleGraph.Frame
