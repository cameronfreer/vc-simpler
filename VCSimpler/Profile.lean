module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.ENat.Lattice

@[expose] public section

/-! # Finite profile systems

Rows are totalized by zero away from their mask. The thinning order is a field
so that the ordinary inclusion order on finsets remains available.
-/

namespace VCSimpler

/-- Whether every nontrivial part must split by deleting two different points.
The original infinitary sentence uses this condition. Finite covers use the
same profile and block calculus without it. -/
class PartPolicy (requireSplits : outParam Bool) : Prop where

/-- Default for the infinitary sentence and its companion results.
The finite-cover construction selects false locally. -/
instance binaryParts : PartPolicy true := ⟨⟩

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {α : Type} [DecidableEq α] [Fintype α]

/-- The proper closed subsets of a nontrivial chart are covered by two
distinct closed subcharts obtained by deleting one point each. -/
def Splits {X : Type} (closed : Finset X → Prop) (U : Finset X) : Prop :=
  ∃ C D, C ⊆ U ∧ D ⊆ U ∧ closed C ∧ closed D ∧ C ≠ D ∧
    C.card + 1 = U.card ∧ D.card + 1 = U.card ∧
    ∀ V, closed V → V ⊂ U → V ⊆ C ∨ V ⊆ D

structure Tables {splitParts : Bool} [PartPolicy splitParts] (α : Type) [DecidableEq α] [Fintype α] where
  closed : Finset α → Prop
  empty_closed : closed ∅
  univ_closed : closed Finset.univ
  singleton_closed (x : α) : closed {x}
  inter_closed {U V} : closed U → closed V → closed (U ∩ V)
  binary {U} : closed U → 1 < U.card → if splitParts then Splits closed U else True
  order : PartialOrder (Finset α)
  row : Finset α → α → ℕ
  row_pos {B x} : x ∈ B → 0 < row B x
  row_outside {B x} : x ∉ B → row B x = 0

namespace Tables

abbrev Thin (p : Tables α) (W B : Finset α) : Prop := p.order.le W B

theorem ext_data {p q : Tables α}
    (closed : ∀ V, p.closed V ↔ q.closed V) (order : ∀ B W, p.Thin B W ↔ q.Thin B W)
    (row : ∀ B x, x ∈ B → p.row B x = q.row B x) : p = q := by
  have hc := funext fun V => propext (closed V)
  have ho : p.order = q.order := PartialOrder.ext order
  have hr : p.row = q.row := by
    funext B x
    by_cases hx : x ∈ B
    · exact row B x hx
    · rw [p.row_outside hx,q.row_outside hx]
  cases p; cases q; cases hc; cases ho; cases hr; rfl

variable (p : Tables α)

def grade (B : Finset α) : ℕ := B.sup (p.row B)

def MinimalOver (B V : Finset α) : Prop :=
  ∀ W, p.Thin W B → W ∩ V = B ∩ V → W = B

def Permitted (B : Finset α) (e : α → ℕ∞) : Prop :=
  (∀ x ∈ B, e x = (p.row B x : ℕ∞)) ∨
  (∀ x ∈ B, e x = (p.grade B : ℕ∞))

noncomputable def threshold (B : Finset α) (r : α → ℕ∞) (t : ℕ∞) : Finset α :=
  B.filter fun x => t ≤ r x

structure Lawful (B : Finset α) (r : α → ℕ∞) : Prop where
  cap : p.Permitted B (fun x => min (r x) (p.grade B : ℕ∞))
  start : p.Thin (threshold B r (p.grade B)) B
  step (n : ℕ) : p.grade B ≤ n → p.Thin (threshold B r (n + 1 : ℕ)) (threshold B r n)

structure Legal : Prop where
  trace {V W B} : p.closed V → p.Thin W B → p.Thin (W ∩ V) (B ∩ V)
  lift {V R B} : p.closed V → p.Thin R (B ∩ V) → ∃ W, p.Thin W B ∧ W ∩ V = R
  row_lawful {V B} : p.closed V → p.Lawful (B ∩ V) (fun x => (p.row B x : ℕ∞))
  minimal {V B} : p.closed V → p.MinimalOver B V →
    p.grade (B ∩ V) = p.grade B ∧ ∀ x ∈ B ∩ V, p.row B x = p.row (B ∩ V) x
  nonminimal {V B} : p.closed V → ¬ p.MinimalOver B V → p.grade (B ∩ V) = p.grade B →
    ∀ x ∈ B ∩ V, p.row B x = p.grade B

theorem row_le_grade {B : Finset α} {x : α} (hx : x ∈ B) :
    p.row B x ≤ p.grade B := Finset.le_sup hx

@[simp] theorem grade_empty : p.grade ∅ = 0 := Finset.sup_empty

theorem grade_eq_zero_iff {B : Finset α} : p.grade B = 0 ↔ B = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have := (p.row_pos hx).trans_le (p.row_le_grade hx)
    omega
  · rintro rfl
    exact p.grade_empty

theorem low_forces_row {B : Finset α} {r : α → ℕ∞} (hr : p.Lawful B r)
    {x : α} (hx : x ∈ B) (hlow : r x < p.grade B) :
    ∀ y ∈ B, min (r y) (p.grade B : ℕ∞) = p.row B y := by
  rcases hr.cap with h | h
  · exact h
  · exact False.elim (hlow.ne ((min_eq_left hlow.le).symm.trans (h x hx)))

end Tables
end VCSimpler
