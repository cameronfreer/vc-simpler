module

public import VCSimpler.FO.UnsignedGeneric

/-! # Filling the remaining labels of a finite table -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

open Finset UnsignedCode

/-- Assign every unlabelled point a common departure after all existing rounds. -/
theorem Labelled.fill {J : Type} [LinearOrder J] [NoMaxOrder J] [Nonempty J]
    {n : ℕ} {p : Data (Fin n)} {l : Fin n → Mark J} (h : Labelled p l) :
    ∃ w : Fin n → Mark J, Labelled p w ∧ (∀ x, w x ≠ none) ∧
      ∀ x, l x ≠ none → w x = l x := by
  have finite := (Set.finite_range l).preimage (Option.some_injective _).injOn
  obtain ⟨b, hb⟩ := (finite.image Prod.fst).bddAbove
  obtain ⟨i, hi⟩ := exists_gt b
  have earlier (x : Fin n) (k : J) (a : ℕ+) (e : l x = some (k,a)) : k < i :=
    lt_of_le_of_lt (hb ⟨(k,a), ⟨x,e⟩, rfl⟩) hi
  let d : ℕ+ := ⟨n + 1, Nat.succ_pos _⟩
  let w (x : Fin n) : Mark J := some ((l x).getD (i,d))
  refine ⟨w, ?_, fun _ => Option.some_ne_none _, ?_⟩
  · intro j C hc
    rcases lt_or_ge j i with hj | hj
    · have st : start w j = start l j := by
        ext x
        change present j (w x) ↔ present j (l x)
        cases e : l x <;> simp [w, e, present, hj.le]
      have tm : (fun x => time j (w x)) = fun x => time j (l x) := by
        funext x
        cases e : l x <;> simp [w, e, time, hj.ne']
      rw [st, tm]
      exact h j C hc
    -- At or after i, every point still present has the same finite time.
    let B := trace (start w j) C
    have late (x) (hx : x ∈ B) : time j (w x) = (d.val : ℕ∞) := by
      have live : present j (w x) := (mem_trace.mp hx).2
      rcases e : l x with _ | ⟨k,a⟩
      · have eq : i = j := le_antisymm hj (by simpa [w, e, present] using live)
        simp [w, e, time, eq]
      · have jk : j ≤ k := by simpa [w, e, present] using live
        exact ((earlier x k a e).not_ge (hj.trans jk)).elim
    have cuts : cut B (fun x => time j (w x)) =
        fun t => if t ≤ d.val then B else ∅ := by
      funext t
      rw [← filter_const]
      apply filter_congr
      intro x hx
      simp only [late x hx, ENat.natCast_le_natCast]
    have stay : Legal p.part p.grade p.cuts B (fun _ => B) :=
      ⟨fun _ _ => rfl, fun _ => Subset.refl _, Or.inr (fun _ _ => rfl),
        Change.refl _, fun _ _ => Change.refl _⟩
    have bound : p.grade B ≤ d.val :=
      (p.bound B).trans ((card_le_univ B).trans (by simp [d]))
    rw [cuts]
    exact stay.truncate p.grade_zero_iff bound
  · intro x hx
    cases e : l x with
    | none => exact (hx e).elim
    | some z => simp [w, e]

end VCSimpler.FO.Unsigned.System.LinearLabels
