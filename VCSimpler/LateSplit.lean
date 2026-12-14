module

public import VCSimpler.TupleMoves
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Monotone.Basic

/-! # A late split with one moving point

E n represents comparison at a cofinal sequence of earlier depths.
The first result needs only the extension rule at the cut. The second
uses finite matches into a single atomic copy over the chosen root.
-/

@[expose] public section

namespace VCSimpler.Delay

open TupleMoves

variable {M : Type*} (E : ℕ → List M → List M → Prop)

def Same (a b : List M) := ∀ n, E n a b

def Isolated (a z : List M) :=
  ∃ n, ∀ b w, Same E a b → E n (a ++ z) (b ++ w) → Same E (a ++ z) (b ++ w)

structure CutLaws : Prop where
  coord : ∀ n, CoordinateLaws (E n)
  down : ∀ {i j a b}, i ≤ j → E j a b → E i a b
  move : ∀ {a b}, Same E a b → ∀ n, Answers (E n) a b

variable {E} (law : CutLaws E)
include law

theorem at_cut : CoordinateLaws (Same E) where
  symm h n := (law.coord n).symm (h n)
  trans h g n := (law.coord n).trans (h n) (g n)
  len h := (law.coord 0).len (h 0)
  take i h n := (law.coord n).take i (h n)
  drop i h n := (law.coord n).drop i (h n)
  swap e h n := (law.coord n).swap e (h n)

theorem isolated_base {c : List M} (atomic : ∀ z, Isolated E c z) : Base (Same E) c := by
  intro z b eq t
  obtain ⟨n,h⟩ := atomic (z ++ t)
  obtain ⟨u,g⟩ := law.move eq n t
  have root := (at_cut law).take c.length eq
  rw [List.take_left] at root
  rw [List.append_assoc] at g ⊢
  have aux := h _ (b.drop c.length ++ u) root
  rw [← List.append_assoc (b.take c.length), List.take_append_drop] at aux
  exact ⟨u,aux g⟩

/-- This works over every prescribed parameter tuple. The quantifier
over shorter tuples covers every proper face at once. -/
theorem first_failure
    (high : Step (Step (Step (Same E))) ≠ Step (Step (Same E))) (c : List M) :
    ∃ d x, ¬ Isolated E c (d ++ [x]) ∧
      ∀ z : List M, z.length ≤ d.length → Isolated E c z := by
  classical
  have ex : ∃ n, ∃ z : List M, z.length = n ∧ ¬ Isolated E c z := by
    by_contra no
    apply high
    apply two_moves_stable (at_cut law) (a := c)
    exact isolated_base law fun z => by
      by_contra h
      exact no ⟨_,z,rfl,h⟩
  obtain ⟨z,hz,miss⟩ := Nat.find_spec ex
  have nz : z ≠ [] := by
    rintro rfl
    apply miss
    refine ⟨0,?_⟩
    intro b w eq p
    have e := (law.coord 0).len p
    rw [List.append_nil,(at_cut law).len eq,List.length_append] at e
    have empty : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa only [empty,List.append_nil] using eq
  refine ⟨z.dropLast,z.getLast nz,by rwa [List.dropLast_concat_getLast],?_⟩
  intro w le
  by_contra bad
  have pos := List.length_pos_iff.mpr nz
  rw [List.length_dropLast] at le
  exact Nat.find_min ex (show w.length < Nat.find ex by omega) ⟨w,rfl,bad⟩

/-- A back-and-forth match into the fixed prime, whose possible choices
may depend on additional parameters or on the requested finite diagram. -/
theorem delayed (c d : List M) (x : M) (P : Set M)
    (miss : ¬ Isolated E c (d ++ [x]))
    (atomic : ∀ y ∈ P, Isolated E c (d ++ [y]))
    (extra : ℕ → ℕ → M → Prop)
    (copy : ∀ i n, ∃ y ∈ P, extra i n y ∧ E n (c ++ d ++ [x]) (c ++ d ++ [y]))
    (budget : ℕ → ℕ) :
    ∃ (y : ℕ → M) (cut : ℕ → ℕ), StrictMono cut ∧
      (∀ i, y i ∈ P ∧ extra i (cut i) (y i) ∧ budget i ≤ cut i) ∧
      (∀ i j, E (cut j) (c ++ d ++ [x]) (c ++ d ++ [y i]) ↔ j ≤ i) ∧
      (∀ i j, i < j → ¬ Same E (c ++ d ++ [y i]) (c ++ d ++ [y j])) := by
  classical
  have split (y : M) (hy : y ∈ P) : ∃ n, ¬ E n (c ++ d ++ [x]) (c ++ d ++ [y]) := by
    by_contra no
    have eq : Same E (c ++ (d ++ [x])) (c ++ (d ++ [y])) := by
      rw [← List.append_assoc,← List.append_assoc]
      intro n
      by_contra e
      exact no ⟨n,e⟩
    obtain ⟨n,h⟩ := atomic y hy
    exact miss ⟨n,fun b w r p => (at_cut law).trans eq
      (h b w r ((law.coord n).trans ((law.coord n).symm (eq n)) p))⟩
  choose pick mem ok agree using copy
  choose fail lost using fun i n => split (pick i n) (mem i n)
  let k : ℕ → ℕ := Nat.rec (budget 0) (fun i n => max (budget (i+1)) (fail i n))
  let y (i : ℕ) := pick i (k i)
  have bound (i : ℕ) : fail i (k i) ≤ k (i+1) := le_max_right ..
  have inc : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h : k i < fail i (k i) :=
      Nat.lt_of_not_ge fun le => lost i _ (law.down le (agree i _))
    exact h.trans_le (bound i)
  have matrix (i j : ℕ) : E (k j) (c ++ d ++ [x]) (c ++ d ++ [y i]) ↔ j ≤ i := by
    refine ⟨fun h => ?_,fun le => law.down (inc.monotone le) (agree i _)⟩
    by_contra bad
    exact lost i _ (law.down ((bound i).trans (inc.monotone (Nat.lt_of_not_ge bad))) h)
  refine ⟨y,k,inc,fun i => ⟨mem i _,ok i _,?_⟩,matrix,?_⟩
  · cases i with
    | zero => exact le_rfl
    | succ i => exact le_max_left ..
  · intro i j lt eq
    exact lt.not_ge ((matrix i j).mp ((law.coord _).trans
      ((matrix j j).mpr le_rfl) ((law.coord _).symm (eq _))))

end VCSimpler.Delay
