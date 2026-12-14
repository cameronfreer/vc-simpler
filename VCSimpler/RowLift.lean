module

public import VCSimpler.BlockLift

/-! # Rows used when two charts are glued over an overlap -/

public section

namespace VCSimpler.Tables

variable {splitParts : Prop} [policy : PartPolicy splitParts]

variable {α : Type} [DecidableEq α] [Fintype α] {p : Tables α}

theorem lawful_cap (h : p.Legal) {B : Finset α} {r : α → ℕ∞} (hr : p.Lawful B r)
    {H : ℕ} (hg : p.grade B ≤ H) : p.Lawful B (fun x => min (r x) (H : ℕ∞)) := by
  have hg' : (p.grade B : ℕ∞) ≤ H := by exact_mod_cast hg
  refine ⟨?_, ?_, ?_⟩
  · simpa only [min_assoc, min_eq_right hg'] using hr.cap
  · rw [threshold_cap hg']
    exact hr.start
  · intro n hn
    by_cases hnext : n+1 ≤ H
    · have h₁ : ((n+1 : ℕ) : ℕ∞) ≤ H := by exact_mod_cast hnext
      have h₂ : (n : ℕ∞) ≤ H := by exact_mod_cast (Nat.le_succ n).trans hnext
      rw [threshold_cap h₁, threshold_cap h₂]
      exact hr.step n hn
    · have hlt : (H : ℕ∞) < ((n+1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_of_not_ge hnext
      have hempty : threshold B (fun x => min (r x) (H : ℕ∞)) (n+1 : ℕ) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hlt.not_ge ((mem_threshold.mp hx).2.trans (min_le_right _ _))
      rw [hempty]
      exact empty_thin h _

/-- Minimality makes both possible caps on the overlap available on the whole
mask. The same construction applies at each occupied block of a lifted donor. -/
theorem lift_on_minimal (h : p.Legal) {V B : Finset α} (hv : p.closed V)
    (hm : p.MinimalOver B V) {r : α → ℕ∞} (hr : p.Lawful (B ∩ V) r) :
    ∃ v, p.Lawful B v ∧ (∀ x ∈ B ∩ V, v x = r x) ∧
      p.MinimalOver (threshold B v ⊤) V := by
  obtain ⟨hg, hrow⟩ := h.minimal hv hm
  have hex : ∃ e, p.Permitted B e ∧ ∀ x ∈ B ∩ V, e x = min (r x) (p.grade B : ℕ∞) := by
    rcases hr.cap with least | uniform
    · exact ⟨fun x => ↑(p.row B x), Or.inl (fun _ _ => rfl), fun x hx => by
        change (p.row B x : ℕ∞) = _
        rw [hrow x hx, ← hg]; exact (least x hx).symm⟩
    · exact ⟨fun _ => ↑(p.grade B), Or.inr (fun _ _ => rfl), fun x hx => by
        rw [← hg]; exact (uniform x hx).symm⟩
  obtain ⟨e, he, hcap⟩ := hex
  obtain ⟨v, hl, hroot, hs⟩ := lift_block h hv hr he hcap
  exact ⟨v, hl, hroot, hs⟩

/-- A finite bound on the prescribed offsets also bounds a lift across a
minimal side. This gives the opposite half of the inherited row at a join. -/
theorem lift_bounded_on_minimal (h : p.Legal) {V B : Finset α} (hv : p.closed V)
    (hm : p.MinimalOver B V) {r : α → ℕ∞} (hr : p.Lawful (B ∩ V) r)
    {H : ℕ} (hg : p.grade B ≤ H) (bound : ∀ x ∈ B ∩ V, r x ≤ H) :
    ∃ v : α → ℕ∞, p.Lawful B v ∧ (∀ x ∈ B ∩ V, v x = r x) ∧ ∀ x, v x ≤ H := by
  obtain ⟨v, hl, hv', _⟩ := lift_on_minimal h hv hm hr
  exact ⟨_, lawful_cap h hl hg, fun x hx => by rw [hv' x hx, min_eq_left (bound x hx)],
    fun _ => min_le_right _ _⟩

theorem minimal_trace_sees_low {B V : Finset α} (hm : p.MinimalOver B V)
    {r : α → ℕ∞} (hr : p.Lawful B r) {t : ℕ} (ht : p.grade B ≤ t)
    (hlow : ∃ x ∈ B, r x < t) : ∃ x ∈ B ∩ V, r x < t := by
  have hthin : ∀ n : ℕ, p.Thin (threshold B r (p.grade B + n : ℕ)) B := by
    intro n
    induction n with
    | zero => simpa using hr.start
    | succ n ih => exact p.order.le_trans _ _ _ (hr.step _ (Nat.le_add_right _ n)) ih
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  by_contra! hall
  have htrace : threshold B r (p.grade B + n : ℕ) ∩ V = B ∩ V := by
    ext x
    simp only [Finset.mem_inter, mem_threshold]
    exact ⟨fun hx => ⟨hx.1.1,hx.2⟩, fun hx => ⟨⟨hx.1, hall x (Finset.mem_inter.mpr hx)⟩,hx.2⟩⟩
  obtain ⟨x, hx, hl⟩ := hlow
  exact hl.not_ge (mem_threshold.mp ((hm _ (hthin n) htrace).symm ▸ hx)).2

end VCSimpler.Tables
