module

public import VCSimpler.ThresholdChain

/-! # Prescribing a cap and lifting the root block (v146, Lemma 1.3) -/

public section

namespace VCSimpler.Tables

variable {α : Type} [DecidableEq α] [Fintype α] {p : Tables α}

theorem permitted_lawful (h : p.Legal) {B : Finset α} {e : α → ℕ∞}
    (he : p.Permitted B e) : p.Lawful B e := by
  rcases he with hl | hu
  · apply lawful_congr (fun x hx => (hl x hx).symm)
    simpa using h.row_lawful (B := B) p.univ_closed
  · exact lawful_congr (fun x hx => (hu x hx).symm) (lawful_const h B le_rfl)

theorem permitted_le_grade {B : Finset α} {e : α → ℕ∞} (he : p.Permitted B e)
    {x : α} (hx : x ∈ B) : e x ≤ p.grade B := by
  rcases he with hl | hu
  · rw [hl x hx]
    exact_mod_cast p.row_le_grade hx
  · exact (hu x hx).le

omit [DecidableEq α] [Fintype α] in
/-- Above all finite offsets the threshold consists precisely of survivors. -/
theorem threshold_eq_survivors (B : Finset α) (v : α → ℕ∞) {t : ℕ}
    (ht : B.sup (fun x => (v x).toNat) < t) : threshold B v t = threshold B v ⊤ := by
  ext x
  simp only [mem_threshold, and_congr_right_iff]
  intro hx
  have hx' := (Finset.le_sup (f := fun y => (v y).toNat) hx).trans_lt ht
  cases h : v x using ENat.recTopCoe with
  | top => simp
  | coe a => simp [h] at hx'; simp; exact_mod_cast hx'

theorem lift_block (h : p.Legal) {V B : Finset α} (hv : p.closed V)
    {r e : α → ℕ∞} (hr : p.Lawful (B ∩ V) r) (he : p.Permitted B e)
    (hcap : ∀ x ∈ B ∩ V, e x = min (r x) (p.grade B : ℕ∞)) :
    ∃ v : α → ℕ∞, p.Lawful B v ∧ (∀ x ∈ B ∩ V, v x = r x) ∧
      (∀ x ∈ B, min (v x) (p.grade B : ℕ∞) = e x) ∧
      p.MinimalOver (threshold B v ⊤) V ∧
      ∀ (t : ℕ), p.grade B < t → ∀ x ∈ B, v x = t → ∃ y ∈ B ∩ V, r y = t := by
  classical
  let k := p.grade B
  let H := threshold B e k
  let R (n : ℕ) := threshold (B ∩ V) r (k+n : ℕ)
  have hs : H ∩ V = R 0 := by
    simp only [H, R, Nat.add_zero, ← threshold_trace, threshold_congr hcap]
    exact threshold_cap le_rfl _ _
  have hrs (n : ℕ) : p.Thin (R (n+1)) (R n) :=
    hr.step (k+n) ((grade_trace_le h hv).trans (Nat.le_add_right k n))
  obtain ⟨W, hzero, htr, hstep, hmin⟩ := lift_chain h hv R hs hrs
  have hw : Antitone W := antitone_nat_of_succ_le fun n => subset_of_thin h (hstep n)
  let v (x : α) := if x ∈ H then lastOffset k W x else e x
  have high {x : α} (hx : x ∈ H) (n : ℕ) :
      ((k+n : ℕ) : ℕ∞) ≤ v x ↔ x ∈ W n := by
    simpa [v, hx] using le_lastOffset_iff (k := k) (n := n) hw (hzero ▸ hx)
  have cuts (n : ℕ) : threshold B v (k+n : ℕ) = W n := by
    ext x
    rw [mem_threshold]
    by_cases hx : x ∈ H
    · exact (and_iff_right ((mem_threshold.mp hx).1 : x ∈ B)).trans (high hx n)
    · have hn : x ∉ W n := fun hxn => hx (hzero ▸ hw (Nat.zero_le n) hxn)
      simp only [hn, iff_false, not_and]
      intro hb hle
      have hk : (k : ℕ∞) ≤ ((k+n : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_add_right k n
      exact hx (mem_threshold.mpr ⟨hb, by simpa [v, hx] using hk.trans hle⟩)
  have bounded (x : α) (hx : x ∈ B) : min (v x) (k : ℕ∞) = e x := by
    by_cases hh : x ∈ H
    · have hk : (k : ℕ∞) ≤ v x := by simpa using (high hh 0).2 (hzero ▸ hh)
      exact (min_eq_right hk).trans (le_antisymm (mem_threshold.mp hh).2 (permitted_le_grade he hx))
    · simpa [v, hh] using min_eq_left (permitted_le_grade he hx)
  have root (x : α) (hx : x ∈ B ∩ V) : v x = r x := by
    apply ENat.eq_of_forall_natCast_le_iff
    intro t
    rcases le_total t k with htk | hkt
    · have ht : (t : ℕ∞) ≤ k := by exact_mod_cast htk
      have eq := (bounded x (Finset.mem_inter.mp hx).1).trans (hcap x hx)
      change min (v x) (k : ℕ∞) = min (r x) (k : ℕ∞) at eq
      simpa only [le_min_iff, ht, and_true] using congrArg (fun z : ℕ∞ => (t : ℕ∞) ≤ z) eq |> Iff.of_eq
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkt
      have eq := congrArg (fun S : Finset α => x ∈ S) ((cuts n) ▸ htr n)
      simpa [R, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2] using Iff.of_eq eq
  have lawful : p.Lawful B v := by
    constructor
    · rcases he with hl | hu
      · exact Or.inl fun x hx => (bounded x hx).trans (hl x hx)
      · exact Or.inr fun x hx => (bounded x hx).trans (hu x hx)
    · have eq : threshold B v k = H := by simpa using (cuts 0).trans hzero
      exact eq ▸ (permitted_lawful h he).start
    · intro t ht
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
      simpa only [← cuts, Nat.add_assoc, k] using hstep n
  refine ⟨v, lawful, root, bounded, ?_, ?_⟩
  · let b := B.sup (fun x => (v x).toNat)
    rw [← threshold_eq_survivors B v (t := k+(b+1)) (by omega), cuts]
    exact hmin b
  · intro t ht x hx hxt
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ht)
    have ht' : t = k+(n+1) := by omega
    have hdiff : R (n+2) ≠ R (n+1) := by
      intro heq
      have heW := hmin n _ (hstep (n+1)) (by rw [htr, htr, heq])
      have hxin : x ∈ W (n+1) := by rw [← cuts, ← ht']; exact mem_threshold.mpr ⟨hx, hxt.ge⟩
      have hxout : x ∉ W (n+2) := by
        rw [← cuts]
        intro hx'
        have hh := (mem_threshold.mp hx').2
        rw [hxt, ENat.natCast_le_natCast] at hh
        omega
      exact hxout (heW ▸ hxin)
    by_contra! hmiss
    apply hdiff
    ext y
    simp only [R, mem_threshold, and_congr_right_iff]
    intro hy
    specialize hmiss y hy
    cases hval : r y using ENat.recTopCoe with
    | top => simp
    | coe m =>
      have hne : m ≠ t := fun hm => hmiss (hval.trans (congrArg Nat.cast hm))
      simp only [ENat.natCast_le_natCast]
      omega

/-- Exact cap criterion, with root-preserving minimal survivors. -/
theorem block_extension_iff (h : p.Legal) {V B : Finset α} (hv : p.closed V)
    {r e : α → ℕ∞} (hr : p.Lawful (B ∩ V) r) (he : p.Permitted B e) :
    (∃ v : α → ℕ∞, p.Lawful B v ∧ (∀ x ∈ B ∩ V, v x = r x) ∧
      (∀ x ∈ B, min (v x) (p.grade B : ℕ∞) = e x) ∧
      p.MinimalOver (threshold B v ⊤) V) ↔
      ∀ x ∈ B ∩ V, e x = min (r x) (p.grade B : ℕ∞) := by
  constructor
  · rintro ⟨v, _, root, cap, _⟩ x hx
    rw [← root x hx]
    exact (cap x (Finset.mem_inter.mp hx).1).symm
  · intro hc
    obtain ⟨v, hv', root, cap, hm, _⟩ := lift_block h hv hr he hc
    exact ⟨v, hv', root, cap, hm⟩

end VCSimpler.Tables
