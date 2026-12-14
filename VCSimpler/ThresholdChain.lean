module

public import VCSimpler.Block

/-! # Lifting a descending sequence through a closed trace -/

@[expose] public section

namespace VCSimpler.Tables

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {α : Type} [DecidableEq α] [Fintype α] {p : Tables α}

theorem lift_chain (h : p.Legal) {V L : Finset α} (hv : p.closed V)
    (R : ℕ → Finset α) (hstart : L ∩ V = R 0)
    (hstep : ∀ n, p.Thin (R (n+1)) (R n)) :
    ∃ W : ℕ → Finset α, W 0 = L ∧ (∀ n, W n ∩ V = R n) ∧
      (∀ n, p.Thin (W (n+1)) (W n)) ∧ ∀ n, p.MinimalOver (W (n+1)) V := by
  classical
  let Trace (n : ℕ) := {S : Finset α // S ∩ V = R n}
  have step (n : ℕ) (S : Trace n) :
      ∃ Z : Trace (n+1), p.Thin Z.val S.val ∧ p.MinimalOver Z.val V := by
    obtain ⟨Z, hz, ht, hm⟩ := exists_minimal_trace (h.lift (B := S.val) hv (S.property ▸ hstep n))
    exact ⟨⟨Z, ht⟩, hz, hm⟩
  let W : (n : ℕ) → Trace n := Nat.rec ⟨L, hstart⟩ fun n S => (step n S).choose
  exact ⟨fun n => (W n).val, rfl, fun n => (W n).property,
    fun n => ((step n (W n)).choose_spec).1, fun n => ((step n (W n)).choose_spec).2⟩

/-- A point still present at the first threshold receives the last offset at
which it remains in the descending chain. -/
noncomputable def lastOffset (k : ℕ) (W : ℕ → Finset α) (x : α) : ℕ∞ := by
  classical
  exact if h : ∃ n, x ∉ W (n+1) then ↑(k + Nat.find h) else ⊤

omit [Fintype α] in
theorem le_lastOffset_iff {k n : ℕ} {W : ℕ → Finset α} (hw : Antitone W) {x : α}
    (hx : x ∈ W 0) : ((k + n : ℕ) : ℕ∞) ≤ lastOffset k W x ↔ x ∈ W n := by
  classical
  unfold lastOffset
  split <;> rename_i he
  · rw [ENat.natCast_le_natCast, Nat.add_le_add_iff_left, Nat.le_find_iff]
    constructor
    · intro ht
      cases n with
      | zero => exact hx
      | succ n => exact not_not.mp (ht n (Nat.lt_succ_self _))
    · intro hn m hmn hm
      exact hm (hw (Nat.succ_le_of_lt hmn) hn)
  · simp only [le_top, true_iff]
    cases n with
    | zero => exact hx
    | succ n => exact Classical.byContradiction fun hn => he ⟨n, hn⟩

end VCSimpler.Tables
