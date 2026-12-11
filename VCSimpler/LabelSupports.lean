module

public import VCSimpler.Stage

/-! # Support losses in the finite sequence of labeled blocks -/

@[expose] public section

namespace VCSimpler

namespace Stamp

theorem present_of_lt {β γ : Ordinal.{0}} (h : β < γ) {s : Stamp} (hs : s.Present γ) :
    s.Present β ∧ s.offset β = ⊤ := by
  rcases s with _ | ⟨δ,n⟩
  · exact ⟨trivial,rfl⟩
  · change γ ≤ δ at hs
    exact ⟨h.le.trans hs, by simp [offset,(h.trans_le hs).ne']⟩

theorem absent_after_low {β γ : Ordinal.{0}} (h : β < γ) {s : Stamp} {H : ℕ}
    (low : s.offset β < H) : ¬ s.Present γ := by
  intro hs
  rw [(present_of_lt h hs).2] at low
  exact not_top_lt low

end Stamp

variable {X : Type} [DecidableEq X] [Fintype X]

omit [DecidableEq X] in
@[simp] theorem mem_startingMask {l : X → Stamp} {x β} :
    x ∈ startingMask l β ↔ (l x).Present β := by simp [startingMask]

omit [DecidableEq X] in
@[simp] theorem mem_finalTop {l : X → Stamp} {x} :
    x ∈ finalTop l ↔ l x = none := by simp [finalTop]

def LowStart (l : X → Stamp) (height : Finset X → ℕ) (B : Finset X) (β : Ordinal.{0}) : Prop :=
  B = startingMask l β ∧ ∃ x ∈ B, (l x).offset β < height B

omit [DecidableEq X] in
theorem LowStart.unique {l : X → Stamp} {height B β γ} (hb : LowStart l height B β)
    (hg : LowStart l height B γ) : β = γ := by
  have noLater {i j} (hi : LowStart l height B i) (hj : LowStart l height B j) : ¬ i < j := by
    intro h
    obtain ⟨x,hx,low⟩ := hi.2
    exact Stamp.absent_after_low h low (mem_startingMask.mp (hj.1 ▸ hx))
  exact le_antisymm (le_of_not_gt (noLater hg hb)) (le_of_not_gt (noLater hb hg))

/-- The two kinds of required comparisons at one block, expressed as a pair
of ambient masks. -/
inductive BlockStep (l : X → Stamp) (height : Finset X → ℕ) (γ : Ordinal.{0}) :
    Finset X → Finset X → Prop
  | start : BlockStep l height γ
      (Tables.threshold (startingMask l γ) (fun x => (l x).offset γ) (height (startingMask l γ)))
      (startingMask l γ)
  | step (n : ℕ) (hn : height (startingMask l γ) ≤ n) : BlockStep l height γ
      (Tables.threshold (startingMask l γ) (fun x => (l x).offset γ) (n+1 : ℕ))
      (Tables.threshold (startingMask l γ) (fun x => (l x).offset γ) n)

namespace BlockStep

variable {l : X → Stamp} {height : Finset X → ℕ} {γ : Ordinal.{0}} {W B : Finset X}

omit [DecidableEq X] in
theorem subset (h : BlockStep l height γ W B) : W ⊆ B := by
  cases h with
  | start => exact fun _ hx => (Tables.mem_threshold.mp hx).1
  | step n _ =>
    intro x hx
    obtain ⟨hs,ho⟩ := Tables.mem_threshold.mp hx
    exact Tables.mem_threshold.mpr ⟨hs,(ENat.natCast_le_natCast.mpr (Nat.le_succ n)).trans ho⟩

omit [DecidableEq X] in
theorem source_subset (h : BlockStep l height γ W B) : B ⊆ startingMask l γ := by
  cases h with
  | start => exact fun _ hx => hx
  | step => exact fun _ hx => (Tables.mem_threshold.mp hx).1

omit [DecidableEq X] in
theorem later_subset (h : BlockStep l height γ W B) {β} (hβ : γ < β) : startingMask l β ⊆ W := by
  intro x hx
  obtain ⟨hp,ht⟩ := Stamp.present_of_lt hβ (mem_startingMask.mp hx)
  cases h <;> exact Tables.mem_threshold.mpr ⟨mem_startingMask.mpr hp,ht ▸ le_top⟩

omit [DecidableEq X] in
theorem top_subset (h : BlockStep l height γ W B) : finalTop l ⊆ W := by
  intro x hx
  have he := mem_finalTop.mp hx
  cases h <;> apply Tables.mem_threshold.mpr <;> simp [he,Stamp.Present,Stamp.offset]

omit [DecidableEq X] in
theorem loses_low (h : BlockStep l height γ W B) (strict : W ≠ B) {β}
    (he : B = startingMask l β) {x} (hx : x ∈ B) (low : (l x).offset β < height B) : x ∉ W := by
  rcases lt_trichotomy β γ with lt | rfl | gt
  · exact (Stamp.absent_after_low lt low (mem_startingMask.mp (h.source_subset hx))).elim
  · rw [he] at low
    cases h with
    | start => exact fun hw => low.not_ge (Tables.mem_threshold.mp hw).2
    | step n hn =>
      exact fun hw => low.not_ge ((ENat.natCast_le_natCast.mpr (hn.trans (Nat.le_succ n))).trans
        (Tables.mem_threshold.mp hw).2)
  · exact (strict (Finset.Subset.antisymm h.subset (he ▸ h.later_subset gt))).elim

end BlockStep
end VCSimpler
