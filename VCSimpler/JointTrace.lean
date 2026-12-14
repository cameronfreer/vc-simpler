module

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Monotone.Basic

/-! # What a diagram needing two exceptional marks must do -/

@[expose] public section

namespace VCSimpler.Cuts

open Set

variable {C X D : Type*}

/-- The full unmarked finite diagram can have extra witnesses. The two
predicates indicate the two required exceptional lists. -/
structure Joint (C X D : Type*) where
  first : C → Prop
  second : X → Prop
  occurs : C → X → D → Prop

variable {C' X' : Type*}

def Joint.sees (A : Joint C X D) (d : D) :=
  ∃ c x, A.first c ∧ A.second x ∧ A.occurs c x d

structure Shadows (A : Joint C X D) (B : Joint C' X' D) : Prop where
  first : ∀ c x d, B.first c → B.occurs c x d → ∃ a y, A.first a ∧ A.occurs a y d
  second : ∀ c x d, B.second x → B.occurs c x d → ∃ a y, A.second y ∧ A.occurs a y d

variable {A : Joint C X D} {B : Joint C' X' D} {d : D}

/-- In the omitting structure we can satisfy either mark separately
on this same diagram. In each case the other mark must fail. -/
theorem split_marks (s : Shadows A B) (yes : B.sees d) (no : ¬A.sees d) :
    (∃ a y, A.occurs a y d ∧ A.first a ∧ ¬A.second y) ∧
    (∃ a y, A.occurs a y d ∧ ¬A.first a ∧ A.second y) := by
  obtain ⟨c,x,hc,hx,hit⟩ := yes
  obtain ⟨a,y,ha,u⟩ := s.first c x d hc hit
  obtain ⟨b,z,hz,v⟩ := s.second c x d hx hit
  exact ⟨⟨a,y,u,ha,fun h => no ⟨a,y,ha,h,u⟩⟩,⟨b,z,v,fun h => no ⟨b,z,h,hz,v⟩,hz⟩⟩

/-- A rectangle seen in the second structure cannot fit inside an
omitted relation in the first when its two sides transfer separately.
There is no cardinality restriction on the family of rectangles. -/
theorem no_rectangles {I : Type*} (l : I → C → Prop) (r : I → X → Prop)
    (l' : I → C' → Prop) (r' : I → X' → Prop)
    (left : ∀ i c, B.first c → l' i c → ∃ a, A.first a ∧ l i a)
    (right : ∀ i x, B.second x → r' i x → ∃ y, A.second y ∧ r i y)
    (yes : B.sees d) (no : ¬A.sees d)
    (sound : ∀ i a y, A.first a → A.second y → l i a → r i y → A.occurs a y d) :
    ¬∀ c x, B.first c → B.second x → B.occurs c x d → ∃ i, l' i c ∧ r' i x := by
  intro cover
  obtain ⟨c,x,hc,hx,hit⟩ := yes
  obtain ⟨i,p,q⟩ := cover c x hc hx hit
  obtain ⟨a,ha,u⟩ := left i c hc p
  obtain ⟨y,hy,v⟩ := right i x hx q
  exact no ⟨a,y,ha,hy,sound i a y ha hy u v⟩

/-- The face disjunct may use both marks. Its witnesses transfer over
a proper face of the parameters, so this disjunct need not be a rectangle. -/
theorem no_mixed_cover {I : Type*} (l : I → C → Prop) (r : I → X → Prop)
    (l' : I → C' → Prop) (r' : I → X' → Prop)
    (left : ∀ i c, B.first c → l' i c → ∃ a, A.first a ∧ l i a)
    (right : ∀ i x, B.second x → r' i x → ∃ y, A.second y ∧ r i y)
    (face : C' → X' → Prop)
    (transfer : ∀ c x, B.first c → B.second x → face c x → A.sees d)
    (yes : B.sees d) (no : ¬A.sees d)
    (sound : ∀ i a y, A.first a → A.second y → l i a → r i y → A.occurs a y d) :
    ¬∀ c x, B.first c → B.second x → B.occurs c x d →
      face c x ∨ ∃ i, l' i c ∧ r' i x := by
  intro cover
  apply no_rectangles l r l' r' left right yes no sound
  exact fun c x hc hx hit =>
    (cover c x hc hx hit).resolve_left (fun u => no (transfer c x hc hx u))

/-- Initial segments indexed by a directed family. In the application
X is the lower part of the second cut, C the first exceptional tuples. -/
structure Sections (C X : Type*) [Preorder C] [Preorder X] where
  row : C → Set X
  mono : Monotone row
  lower : ∀ c x y, x ≤ y → y ∈ row c → x ∈ row c
  proper : ∀ c, ∃ x, x ∉ row c
  cover : ∀ x, ∃ c, x ∈ row c

variable [Preorder C] [Preorder X]

/-- Both indices may be required to dominate arbitrary prescribed
sequences. This yields cofinal sequences on countable carriers. -/
theorem half_graph (s : Sections C X)
    (dc : ∀ a b : C, ∃ c, a ≤ c ∧ b ≤ c)
    (dx : ∀ a b : X, ∃ x, a ≤ x ∧ b ≤ x)
    (u : ℕ → C) (v : ℕ → X) :
    ∃ (c : ℕ → C) (x : ℕ → X), StrictMono c ∧ StrictMono x ∧
      (∀ i, u i ≤ c i ∧ v i ≤ x i) ∧ (∀ i j, x j ∈ s.row (c i) ↔ j ≤ i) := by
  have step (n : ℕ) (p : C × X) :
      ∃ q : C × X, (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∧ (u n ≤ q.1 ∧ v n ≤ q.2) ∧
        q.2 ∉ s.row p.1 ∧ q.2 ∈ s.row q.1 := by
    obtain ⟨w,hw⟩ := s.proper p.1
    obtain ⟨a,hp,hv⟩ := dx p.2 (v n)
    obtain ⟨x,ha,hwx⟩ := dx a w
    obtain ⟨b,hb⟩ := s.cover x
    obtain ⟨e,he,hu⟩ := dc p.1 (u n)
    obtain ⟨c,hc,hbc⟩ := dc e b
    exact ⟨(c,x),⟨he.trans hc,hp.trans ha⟩,⟨hu.trans hc,hv.trans ha⟩,
      fun h => hw (s.lower _ _ _ hwx h),s.mono hbc hb⟩
  choose next h using step
  let r : ℕ → C × X := Nat.rec (next 0 (u 0,v 0)) (fun i p => next (i+1) p)
  have seq (i : ℕ) : r (i+1) = next (i+1) (r i) := rfl
  have diag (i : ℕ) : (r i).2 ∈ s.row (r i).1 := by
    cases i with
    | zero => exact (h 0 (u 0,v 0)).2.2.2
    | succ j => exact (h (j+1) (r j)).2.2.2
  have cm : StrictMono (fun i => (r i).1) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have k := h (i+1) (r i)
    exact lt_of_le_not_ge k.1.1 (fun back => k.2.2.1 (s.mono back k.2.2.2))
  have xm : StrictMono (fun i => (r i).2) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have k := h (i+1) (r i)
    exact lt_of_le_not_ge k.1.2 (fun back => k.2.2.1 (s.lower _ _ _ back (diag i)))
  refine ⟨_,_,cm,xm,?_,?_⟩
  · intro i
    cases i with
    | zero => exact (h 0 (u 0,v 0)).2.1
    | succ j => exact (h (j+1) (r j)).2.1
  · intro i j
    constructor
    · intro hit
      by_contra bad
      have le := Nat.lt_of_not_ge bad
      have z := s.lower _ _ _ (xm.monotone (Nat.succ_le_of_lt le)) hit
      rw [seq] at z
      exact (h (i+1) (r i)).2.2.1 z
    · exact fun le => s.mono (cm.monotone le) (diag j)

end VCSimpler.Cuts
