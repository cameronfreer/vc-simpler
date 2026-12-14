module

public import VCSimpler.FO.AuxiliaryEffectiveDiagram
public import VCSimpler.FO.TestIndices
public import Mathlib.Computability.Primrec.List

/-! # Arithmetic of the actual relation codes and triangle test lengths -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveTests

open TestIndices UnsignedCode Encodable

/-- Even an unsuccessful or noncanonical decoding cannot read an arity larger
than the input. The first projection of the outer pair is the raw arity. -/
private theorem decode_bound (i : ℕ) :
    (((decode i : Option (Atom lang)).map Atom.arity).getD 0) ≤ i := by
  cases e : (decode i : Option (Atom lang)) with
  | none => exact Nat.zero_le _
  | some a =>
    have h : ((decode i : Option (Atom lang)).map Atom.n) =
        ((decode i.unpair.2 :
          Option (lang.Relations i.unpair.1 × Bool × Pattern i.unpair.1)).map
          fun _ => i.unpair.1) := by
      simp only [decode_ofEquiv, decode_sigma_val, decode_nat, Option.bind_some, Option.map_map]
      rfl
    rw [e] at h
    have hn : a.n = i.unpair.1 := by
      generalize (decode i.unpair.2 :
        Option (lang.Relations i.unpair.1 × Bool × Pattern i.unpair.1)) = d at h
      cases d with
      | none => contradiction
      | some _ => exact Option.some.inj h
    have bound : a.pattern.positions.card ≤ a.n := by
      simpa using Finset.card_le_univ a.pattern.positions
    exact bound.trans (hn.trans_le (Nat.unpair_left_le i))

theorem lengthAt_eq (i : ℕ) : Atom.lengthAt lang i = i + 6 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Atom.lengthAt, ih, max_eq_left ((decode_bound i).trans (by omega))]

theorem size_eq (a : Atom lang) : a.size = a.serial + 7 :=
  lengthAt_eq (a.serial + 1)

open EffectiveDiagram (primrec_width)

def levelSize (n t : ℕ) : Option ℕ :=
  if t < 4 then some 1 else if t < 6 then some 3 else
  if t = 6 then some (n * Supports.Rule.factorial.width n + 2) else none

theorem primrec_levelSize : Primrec₂ levelSize := by
  open Primrec in
    exact (Primrec.ite (nat_lt.comp snd (const 4)) (const (some 1))
      (Primrec.ite (nat_lt.comp snd (const 6)) (const (some 3))
        (Primrec.ite (Primrec.eq.comp snd (const 6))
          (option_some.comp (nat_add.comp
            (nat_mul.comp fst (primrec_width.comp fst)) (const 2))) (const none)))).to₂

/-- The pair consists of the level and the stock code at that level.
At levels from two onwards even tags are level symbols, odd tags transitions. -/
def symbolArity (s : ℕ × ℕ) : Option ℕ :=
  if s.1 = 0 then
    if s.2 = 1 then some 2 else if s.2 < 3 then some 1 else none
  else if s.1 = 1 then levelSize 1 s.2
  else if s.2 % 2 = 0 then levelSize s.1 (s.2 / 2)
  else if s.2 = 1 then some 2
  else if s.2 = 3 then
    some (1 + Supports.Rule.factorial.width (s.1 - 1) + Supports.Rule.factorial.width s.1)
  else none

open Primrec in
theorem primrec_symbolArity : Primrec symbolArity := by
  exact Primrec.ite (Primrec.eq.comp fst (const 0))
    (Primrec.ite (Primrec.eq.comp snd (const 1)) (const (some 2))
      (Primrec.ite (nat_lt.comp snd (const 3)) (const (some 1)) (const none)))
    (Primrec.ite (Primrec.eq.comp fst (const 1)) (primrec_levelSize.comp (const 1) snd)
      (Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
        (primrec_levelSize.comp fst (nat_div.comp snd (const 2)))
        (Primrec.ite (Primrec.eq.comp snd (const 1)) (const (some 2))
          (Primrec.ite (Primrec.eq.comp snd (const 3))
            (option_some.comp (nat_add.comp (nat_add.comp (const 1)
              (primrec_width.comp (nat_sub.comp fst (const 1)))) (primrec_width.comp fst)))
            (const none)))))

private theorem levelSize_sound {n t m : ℕ} (h : levelSize n t = some m) :
    ∃ x : Level, encode x = t ∧ ForRule.levelArity .factorial n x = m := by
  have ht : t ≤ 6 := by
    by_contra! hu
    simp [levelSize, show ¬ t < 4 by omega, show ¬ t < 6 by omega, show t ≠ 6 by omega] at h
  have cases' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.constant, rfl, Option.some.inj h⟩
  · exact ⟨.nodes, rfl, Option.some.inj h⟩
  · exact ⟨.vertices, rfl, Option.some.inj h⟩
  · exact ⟨.marked, rfl, Option.some.inj h⟩
  · exact ⟨.similarity, rfl, Option.some.inj h⟩
  · exact ⟨.weight, rfl, Option.some.inj h⟩
  · exact ⟨.table, rfl, Option.some.inj h⟩

/-- The representation of an actual relation by two natural numbers. -/
def symbol {n : ℕ} (R : lang.Relations n) : ℕ × ℕ := (R.val.1, encode R.val.2)

theorem symbolArity_symbol {n : ℕ} (R : lang.Relations n) :
    symbolArity (symbol R) = some n := by
  rcases R with ⟨⟨_ | _ | k, t⟩, rfl⟩
  · cases (show SignedCode.Base from t) <;> rfl
  · cases (show Level from t) <;> rfl
  · simp only [symbolArity, symbol, Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte]
    rcases (show Level ⊕ SignedCode.Transition from t) with x | x
    · have et : encode (show stock (k+2) from Sum.inl x) = 2 * encode x := rfl
      simp only [et, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2), ↓reduceIte]
      cases x <;> rfl
    · have et : encode (show stock (k+2) from Sum.inr x) = 2 * encode x + 1 := rfl
      simp only [et, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.succ_ne_zero,
        ↓reduceIte]
      cases x <;> rfl

theorem symbolArity_iff {s : ℕ × ℕ} {n : ℕ} :
    symbolArity s = some n ↔ ∃ R : lang.Relations n, symbol R = s := by
  refine ⟨?_, by rintro ⟨R, rfl⟩; exact symbolArity_symbol R⟩
  rcases s with ⟨_ | _ | k, t⟩
  · intro h
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by
      by_contra! hu
      simp [symbolArity, hu.2.1, show ¬ t < 3 by omega] at h
    rcases ht with rfl | rfl | rfl
    · exact ⟨⟨⟨0, SignedCode.Base.order⟩, Option.some.inj h⟩, rfl⟩
    · exact ⟨⟨⟨0, SignedCode.Base.lt⟩, Option.some.inj h⟩, rfl⟩
    · exact ⟨⟨⟨0, SignedCode.Base.initial⟩, Option.some.inj h⟩, rfl⟩
  · intro h
    obtain ⟨x, rfl, hx⟩ := levelSize_sound (n := 1) (t := t) h
    exact ⟨⟨⟨1, x⟩, hx⟩, rfl⟩
  · intro h
    simp only [symbolArity, Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte] at h
    split at h
    · obtain ⟨x, hx, ha⟩ := levelSize_sound h
      refine ⟨⟨⟨k+2, Sum.inl x⟩, ha⟩, Prod.ext rfl ?_⟩
      change 2 * encode x = t
      omega
    · split at h
      · subst t
        exact ⟨⟨⟨k+2, Sum.inr SignedCode.Transition.parent⟩, Option.some.inj h⟩, rfl⟩
      · split at h
        · subst t
          exact ⟨⟨⟨k+2, Sum.inr SignedCode.Transition.transport⟩, Option.some.inj h⟩, rfl⟩
        · contradiction

end VCSimpler.FO.Auxiliary.EffectiveTests
