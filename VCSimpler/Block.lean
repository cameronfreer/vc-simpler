module

public import VCSimpler.Restriction

/-! # Restriction of lawful blocks -/

@[expose] public section

namespace VCSimpler.Tables

variable {splitParts : Prop} [policy : PartPolicy splitParts]

variable {α : Type} [DecidableEq α] [Fintype α] {p : Tables α}

omit [DecidableEq α] [Fintype α] in
@[simp] theorem mem_threshold {B : Finset α} {r : α → ℕ∞} {t : ℕ∞} {x : α} :
    x ∈ threshold B r t ↔ x ∈ B ∧ t ≤ r x := Finset.mem_filter

omit [Fintype α] in
theorem threshold_congr {B : Finset α} {r s : α → ℕ∞}
    (h : ∀ x ∈ B, r x = s x) (t : ℕ∞) : threshold B r t = threshold B s t := by
  ext x
  by_cases hx : x ∈ B <;> simp [hx, h]

theorem lawful_congr {B : Finset α} {r s : α → ℕ∞}
    (h : ∀ x ∈ B, r x = s x) (hr : p.Lawful B r) : p.Lawful B s := by
  constructor
  · rcases hr.cap with hl | hu
    · exact Or.inl fun x hx => by simpa only [h x hx] using hl x hx
    · exact Or.inr fun x hx => by simpa only [h x hx] using hu x hx
  · rw [← threshold_congr h]
    exact hr.start
  · intro n hn
    simpa only [← threshold_congr h] using hr.step n hn

omit [Fintype α] in
theorem threshold_trace (B V : Finset α) (r : α → ℕ∞) (t : ℕ∞) :
    threshold (B ∩ V) r t = threshold B r t ∩ V := by
  ext x
  simp only [mem_threshold, Finset.mem_inter]
  tauto

omit [DecidableEq α] [Fintype α] in
theorem threshold_const (B : Finset α) (c t : ℕ∞) :
    threshold B (fun _ => c) t = if t ≤ c then B else ∅ := by
  by_cases h : t ≤ c <;> ext x <;> simp [h]

theorem lawful_const (h : p.Legal) (B : Finset α) {c : ℕ∞}
    (hc : (p.grade B : ℕ∞) ≤ c) : p.Lawful B (fun _ => c) := by
  refine ⟨Or.inr (fun _ _ => min_eq_right hc), ?_, ?_⟩
  · simpa [threshold_const, hc] using p.order.le_refl B
  · intro n _
    rw [threshold_const, threshold_const]
    split_ifs with hsucc hn hn
    · exact p.order.le_refl _
    · exact False.elim (hn (le_trans (by exact_mod_cast Nat.le_succ n) hsucc))
    · exact empty_thin h _
    · exact p.order.le_refl _

omit [DecidableEq α] [Fintype α] in
theorem threshold_cap {t k : ℕ∞} (ht : t ≤ k) (B : Finset α) (r : α → ℕ∞) :
    threshold B (fun x => min (r x) k) t = threshold B r t := by
  ext x
  simp [le_min_iff, ht]

theorem restrict_lawful (h : p.Legal) {B V : Finset α} (hv : p.closed V)
    {r : α → ℕ∞} (hr : p.Lawful B r) : p.Lawful (B ∩ V) r := by
  let k := p.grade B
  let j := p.grade (B ∩ V)
  have hj : j ≤ k := grade_trace_le h hv
  have hj' : (j : ℕ∞) ≤ k := by exact_mod_cast hj
  let capped := fun x => min (r x) (k : ℕ∞)
  have hc : p.Lawful (B ∩ V) capped := by
    rcases hr.cap with hl | hu
    · exact lawful_congr (fun x hx => (hl x (Finset.mem_inter.mp hx).1).symm) (h.row_lawful hv)
    · exact lawful_congr (fun x hx => (hu x (Finset.mem_inter.mp hx).1).symm)
        (lawful_const h _ hj')
  have eqcap (x : α) : min (capped x) (j : ℕ∞) = min (r x) (j : ℕ∞) := by
    simp [capped, min_assoc, min_eq_right hj']
  refine ⟨?_, ?_, ?_⟩
  · change p.Permitted (B ∩ V) (fun x => min (r x) (j : ℕ∞))
    rw [← funext eqcap]
    exact hc.cap
  · change p.Thin (threshold (B ∩ V) r j) (B ∩ V)
    rw [← threshold_cap hj']
    exact hc.start
  · intro n hn
    by_cases hnk : n < k
    · have h₁ : ((n + 1 : ℕ) : ℕ∞) ≤ k := by exact_mod_cast hnk
      have h₂ : (n : ℕ∞) ≤ k := by exact_mod_cast hnk.le
      simpa only [capped, threshold_cap h₁, threshold_cap h₂] using hc.step n hn
    · simpa only [threshold_trace] using h.trace hv (hr.step n (by omega))

end VCSimpler.Tables
