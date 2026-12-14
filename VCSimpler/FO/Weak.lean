module

public import VCSimpler.BlockLift

/-! # Size-bounded profiles for the direct first-order construction

Parts need only be intersection closed and contain the empty set, singletons
and the whole. The row agreement law applies only to minimal masks.
-/

@[expose] public section

namespace VCSimpler.Tables

local instance : PartPolicy false := ⟨⟩

variable {α : Type} [DecidableEq α] [Fintype α]

/-- The three trace laws with the order and size bounds. -/
structure WeakLegal (p : Tables α) : Prop where
  row_bound {B x} : x ∈ B → p.row B x ≤ B.card
  subset_of_thin {W B} : p.Thin W B → W ⊆ B
  empty_thin (B) : p.Thin ∅ B
  trace {V W B} : p.closed V → p.Thin W B → p.Thin (W ∩ V) (B ∩ V)
  lift {V R B} : p.closed V → p.Thin R (B ∩ V) → ∃ W, p.Thin W B ∧ W ∩ V = R
  row_lawful {V B} : p.closed V → p.Lawful (B ∩ V) (fun x => (p.row B x : ℕ∞))
  minimal {V B} : p.closed V → p.MinimalOver B V →
    p.grade (B ∩ V) = p.grade B ∧ ∀ x ∈ B ∩ V, p.row B x = p.row (B ∩ V) x

theorem Legal.toWeakLegal {p : Tables α} (h : p.Legal)
    (bound : ∀ B x, x ∈ B → p.row B x ≤ B.card) : p.WeakLegal where
  row_bound := bound _ _
  subset_of_thin := Tables.subset_of_thin h
  empty_thin := Tables.empty_thin h
  trace := h.trace
  lift := h.lift
  row_lawful := h.row_lawful
  minimal := h.minimal

namespace WeakLegal

variable {p : Tables α}

theorem grade_le_card (h : p.WeakLegal) (B : Finset α) : p.grade B ≤ B.card :=
  Finset.sup_le fun _ hx => h.row_bound hx

theorem minimalOver_iff_factor (h : p.WeakLegal) {B Y V : Finset α}
    (hy : p.closed Y) (hv : V ⊆ Y) :
    p.MinimalOver B V ↔ p.MinimalOver B Y ∧ p.MinimalOver (B ∩ Y) V := by
  have cut (S : Finset α) : S ∩ Y ∩ V = S ∩ V := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hv]
  constructor
  · intro hm
    refine ⟨hm.mono hv,fun R hr ht => ?_⟩
    obtain ⟨W, hw, hwr⟩ := h.lift hy hr
    have he : W = B := hm W hw (by simpa only [← hwr, cut] using ht)
    simpa [he] using hwr.symm
  · rintro ⟨hby, hyv⟩ W hw ht
    exact hby W hw (hyv _ (h.trace hy hw) (by simpa only [cut] using ht))

theorem row_trace_le (h : p.WeakLegal) {V B : Finset α} (hv : p.closed V)
    {x : α} (hx : x ∈ B ∩ V) : p.row (B ∩ V) x ≤ p.row B x :=
  ENat.natCast_le_natCast.mp ((h.row_lawful hv).row_le hx)

theorem grade_trace_le (h : p.WeakLegal) {V B : Finset α} (hv : p.closed V) :
    p.grade (B ∩ V) ≤ p.grade B :=
  Finset.sup_le fun _ hx => (row_trace_le h hv hx).trans (p.row_le_grade (Finset.mem_inter.mp hx).1)

theorem lawful_const (h : p.WeakLegal) (B : Finset α) {c : ℕ∞}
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

theorem restrict_lawful (h : p.WeakLegal) {B V : Finset α} (hv : p.closed V)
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

theorem permitted_lawful (h : p.WeakLegal) {B : Finset α} {e : α → ℕ∞}
    (he : p.Permitted B e) : p.Lawful B e := by
  rcases he with hl | hu
  · apply lawful_congr (fun x hx => (hl x hx).symm)
    simpa using h.row_lawful (B := B) p.univ_closed
  · exact lawful_congr (fun x hx => (hu x hx).symm) (lawful_const h B le_rfl)

theorem lift_chain (h : p.WeakLegal) {V L : Finset α} (hv : p.closed V)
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


/-- If a minimal threshold loses a point at time t, its trace loses one too. -/
private theorem trace_departure {B V : Finset α} {v : α → ℕ∞} {t : ℕ}
    (hm : p.MinimalOver (threshold B v t) V)
    (hs : p.Thin (threshold B v (t+1 : ℕ)) (threshold B v t))
    {x : α} (hx : x ∈ B) (hxv : v x = t) :
    ∃ y ∈ B ∩ V, v y = t := by
  by_contra! none
  have eq : threshold B v (t+1 : ℕ) = threshold B v t := by
    apply hm _ hs
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨hy, hv⟩ := Finset.mem_inter.mp hy
      obtain ⟨hb, le⟩ := mem_threshold.mp hy
      exact Finset.mem_inter.mpr ⟨mem_threshold.mpr ⟨hb,
        (ENat.natCast_le_natCast.mpr (Nat.le_succ t)).trans le⟩, hv⟩
    · intro y hy
      obtain ⟨hy, hv⟩ := Finset.mem_inter.mp hy
      obtain ⟨hb, le⟩ := mem_threshold.mp hy
      refine Finset.mem_inter.mpr ⟨mem_threshold.mpr ⟨hb, ?_⟩, hv⟩
      have lt := lt_of_le_of_ne le (none y (Finset.mem_inter.mpr ⟨hb, hv⟩)).symm
      cases e : v y using ENat.recTopCoe with
      | top => exact le_top
      | coe n =>
        rw [e] at lt
        exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp lt))
  have mem : x ∈ threshold B v t := mem_threshold.mpr ⟨hx, hxv.ge⟩
  rw [← eq] at mem
  have bad := (mem_threshold.mp mem).2
  rw [hxv] at bad
  exact Nat.not_succ_le_self t (ENat.natCast_le_natCast.mp bad)

/-- Lift with the prescribed cap. Every threshold strictly above the grade
is minimal over the root, so every finite departure there occurs on the root. -/
theorem lift_schedule (h : p.WeakLegal) {V B : Finset α} (hv : p.closed V)
    {r e : α → ℕ∞} (hr : p.Lawful (B ∩ V) r) (he : p.Permitted B e)
    (hcap : ∀ x ∈ B ∩ V, e x = min (r x) (p.grade B : ℕ∞)) :
    ∃ v : α → ℕ∞, p.Lawful B v ∧ (∀ x ∈ B ∩ V, v x = r x) ∧
      p.MinimalOver (threshold B v ⊤) V ∧
      (∀ x ∈ B, min (v x) (p.grade B : ℕ∞) = e x) ∧
      (∀ t : ℕ, p.grade B < t → p.MinimalOver (threshold B v t) V) ∧
      ∀ t : ℕ, p.grade B < t → ∀ x ∈ B, v x = t → ∃ y ∈ B ∩ V, r y = t := by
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
  have minimal_cut (t : ℕ) (ht : k < t) : p.MinimalOver (threshold B v t) V := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ht
    rw [show t = k + (n+1) by omega, cuts]
    exact hmin n
  refine ⟨v, lawful, root, ?_, bounded, minimal_cut, ?_⟩
  · let b := B.sup (fun x => (v x).toNat)
    rw [← threshold_eq_survivors B v (t := k+(b+1)) (by omega)]
    exact minimal_cut _ (by omega)
  · intro t ht x hx heq
    obtain ⟨y, hy, ey⟩ := trace_departure (minimal_cut t ht) (lawful.step t ht.le) hx heq
    exact ⟨y, hy, (root y hy).symm.trans ey⟩

theorem lift_block (h : p.WeakLegal) {V B : Finset α} (hv : p.closed V)
    {r e : α → ℕ∞} (hr : p.Lawful (B ∩ V) r) (he : p.Permitted B e)
    (hcap : ∀ x ∈ B ∩ V, e x = min (r x) (p.grade B : ℕ∞)) :
    ∃ v : α → ℕ∞, p.Lawful B v ∧ (∀ x ∈ B ∩ V, v x = r x) ∧
      p.MinimalOver (threshold B v ⊤) V := by
  obtain ⟨v, hl, keep, hm, _⟩ := h.lift_schedule hv hr he hcap
  exact ⟨v, hl, keep, hm⟩

theorem lift_on_minimal (h : p.WeakLegal) {V B : Finset α} (hv : p.closed V)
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
  exact h.lift_block hv hr he hcap

end WeakLegal
end VCSimpler.Tables
