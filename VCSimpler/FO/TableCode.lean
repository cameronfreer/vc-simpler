module

public import VCSimpler.FO.Weak
public import Mathlib.Data.Fintype.EquivFin

/-! # Reading finite masks from the single table predicate on a low block -/

@[expose] public section

namespace VCSimpler.FO.TableCode

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {α I : Type} [DecidableEq α] {n : ℕ} [NeZero n]

def mask (a : Fin n → α) : Finset α := Finset.univ.image a

/-- Pad a mask to length n, placing any specified member first. -/
theorem exists_list {A : Finset α} (size : A.card ≤ n) {x : α} (hx : x ∈ A) :
    ∃ a : Fin n → α, mask a = A ∧ a 0 = x := by
  let : Nonempty A := ⟨⟨x, hx⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin n)
    (by simpa using size)
  let s := Equiv.swap 0 (e ⟨x, hx⟩)
  have left := Function.leftInverse_invFun e.injective
  refine ⟨fun i => (Function.invFun e (s i)).val, ?_, ?_⟩
  · ext y
    simp only [mask, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (Function.invFun e (s i)).property
    · intro hy
      exact ⟨s.symm (e ⟨y, hy⟩), by rw [s.apply_symm_apply, left ⟨y, hy⟩]⟩
  · dsimp only
    rw [show s 0 = e ⟨x, hx⟩ from Equiv.swap_apply_left .., left ⟨x, hx⟩]

variable [Fintype α] (p : Tables α) (t : ℕ → I)

def R (a b : Fin n → α) (u : I) : Prop :=
  p.Thin (mask b) (mask a) ∧ u = t (p.row (mask a) (a 0))

theorem row_iff (ht : Function.Injective t) {A : Finset α} (size : A.card ≤ n)
    {x : α} (hx : x ∈ A) (k : ℕ) :
    p.row A x = k ↔ ∃ a : Fin n → α, mask a = A ∧ a 0 = x ∧ R p t a a (t k) := by
  constructor
  · intro h
    obtain ⟨a, ha, h₀⟩ := exists_list size hx
    exact ⟨a, ha, h₀, p.order.le_refl _, by rw [ha, h₀, h]⟩
  · rintro ⟨a, rfl, rfl, _, h⟩
    exact ht h.symm

theorem thin_iff (hp : p.WeakLegal) {A B : Finset α} (size : A.card ≤ n) :
    p.Thin B A ↔ B = ∅ ∨ ∃ (a b : Fin n → α) (u : I),
      mask a = A ∧ mask b = B ∧ R p t a b u := by
  constructor
  · intro h
    rcases B.eq_empty_or_nonempty with hB | ⟨x, hx⟩
    · exact Or.inl hB
    have sub := hp.subset_of_thin h
    obtain ⟨a, ha, _⟩ := exists_list size (sub hx)
    obtain ⟨b, hb, _⟩ := exists_list ((Finset.card_le_card sub).trans size) hx
    exact Or.inr ⟨a, b, _, ha, hb, by rwa [ha, hb], rfl⟩
  · rintro (rfl | ⟨a, b, u, rfl, rfl, h, _⟩)
    · exact hp.empty_thin _
    · exact h

theorem diagonal (bound : ∀ A x, x ∈ A → p.row A x ≤ A.card) (x : α) (u : I) :
    R p t (fun _ : Fin n => x) (fun _ => x) u ↔ u = t 1 := by
  have hm : mask (fun _ : Fin n => x) = {x} := by ext; simp [mask, eq_comm]
  have one : p.row {x} x = 1 := Nat.le_antisymm
    (by simpa using bound {x} x (by simp)) (p.row_pos (by simp))
  unfold R
  rw [hm, one, and_iff_right (p.order.le_refl _)]

end VCSimpler.FO.TableCode
