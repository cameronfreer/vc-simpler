module

public import VCSimpler.Successor
public import VCSimpler.Descent

/-! # Recover a minimal successor donor from one sufficiently high cap -/

public section

namespace VCSimpler.Chart

variable {X : Type} [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

theorem top_eq_last_threshold (D : Chart X (Order.succ ξ)) :
    finalTop D.label = Tables.threshold (startingMask D.label ξ) (fun i => (D.label i).offset ξ) ⊤ := by
  ext i
  simp only [mem_finalTop,Tables.mem_threshold,mem_startingMask,top_le_iff]
  constructor
  · intro h; simp [h,Stamp.Present,Stamp.offset]
  · rintro ⟨hp,h⟩
    rcases Stamp.offset_at_successor (D.visible i) hp with done | ⟨n,hn⟩
    · exact done
    · simp [hn,Stamp.offset] at h

theorem rigid_at_cap {D E : Chart X (Order.succ ξ)} (tables : E.tables = D.tables)
    (proj : ∀ i, (E.label i).project ξ = (D.label i).project ξ)
    {V : Finset X} (root : ∀ i ∈ V, E.label i = D.label i)
    (minimal : D.tables.MinimalOver (finalTop D.label) V) {H : ℕ}
    (high : D.tables.grade (startingMask D.label ξ) ≤ H)
    (above : ∀ i ∈ startingMask D.label ξ, (D.label i).offset ξ ≠ ⊤ → (D.label i).offset ξ < H)
    (cap : ∀ i ∈ startingMask D.label ξ,
      min ((E.label i).offset ξ) (H : ℕ∞) = min ((D.label i).offset ξ) H) :
    E.label = D.label := by
  let B := startingMask D.label ξ
  let v := fun i => (E.label i).offset ξ
  have start : startingMask E.label ξ = B := by
    ext i; simp only [B,mem_startingMask,← Stamp.project_eq_none,proj]
  have atH : Tables.threshold B v H = finalTop D.label := by
    rw [D.top_eq_last_threshold]
    ext i
    simp only [Tables.mem_threshold,top_le_iff]
    constructor
    · rintro ⟨hi,h⟩
      refine ⟨hi,by_contra fun n => ?_⟩
      have lt := above i hi n
      exact lt.ne ((min_eq_left lt.le).symm.trans ((cap i hi).symm.trans (min_eq_right h)))
    · rintro ⟨hi,ht⟩
      exact ⟨hi,min_eq_right_iff.mp (by simpa [ht] using cap i hi)⟩
  have thin := Tables.survivors_thin_threshold (E.blocks ξ (Order.lt_succ ξ)) (show
    E.tables.grade (startingMask E.label ξ) ≤ H by simpa only [tables,start] using high)
  rw [← E.top_eq_last_threshold] at thin
  change E.tables.Thin (finalTop E.label) (Tables.threshold (startingMask E.label ξ) v H) at thin
  rw [start,atH,tables] at thin
  have tops := minimal _ thin (by
    ext i
    by_cases h : i ∈ V
    · simp [h,root i h]
    · simp [h])
  funext i
  apply Stamp.successor_ext (E.visible i) (D.visible i) (proj i)
  intro hp
  have hi : i ∈ B := start ▸ mem_startingMask.mpr hp
  by_cases ht : (D.label i).offset ξ = ⊤
  · have it : i ∈ finalTop D.label := D.top_eq_last_threshold ▸ Tables.mem_threshold.mpr ⟨hi,ht.ge⟩
    have et := mem_finalTop.mp (tops ▸ it : i ∈ finalTop E.label)
    rw [et,ht]; rfl
  · have lt := above i hi ht
    have eq := (cap i hi).trans (min_eq_left lt.le)
    rcases le_total ((E.label i).offset ξ) (H : ℕ∞) with h | h
    · exact (min_eq_left h).symm.trans eq
    · exact (lt.ne (eq.symm.trans (min_eq_right h))).elim

end VCSimpler.Chart
