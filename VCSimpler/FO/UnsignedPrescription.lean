module

public import VCSimpler.FO.UnsignedCovers

/-! # Finite prescriptions for copying at a cut

Write D for the requested remainder, D ∩ A for the root, and H for the
grade of the cover. The limiting schedule determines only the cap through
g D. The actual cover determines the entire root trace through H.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned

open Finset

section Finite

variable {X : Type*} [DecidableEq X] {P : Finset X → Prop} {g : Finset X → ℕ}
  {row : Finset X → ℕ → Finset X} {A D : Finset X} {H : ℕ}
  {r b s : ℕ → Finset X}

/-- The two possible traces of a permitted cap on D. -/
def RootCap (g : Finset X → ℕ) (row : Finset X → ℕ → Finset X)
    (D A : Finset X) (b : ℕ → Finset X) : Prop :=
  (∀ t ≤ g D, b t = row D t ∩ A) ∨ (∀ t ≤ g D, b t = D ∩ A)

/-- A bounded schedule for the requested side of the amalgam. We may even
choose constant H when just the root stays full through H. -/
structure Prescription (P : Finset X → Prop) (g : Finset X → ℕ)
    (row : Finset X → ℕ → Finset X) (D A : Finset X) (H : ℕ)
    (r s : ℕ → Finset X) : Prop where
  legal : Legal P g row D s
  bounded : ∀ t, H < t → s t = ∅
  trace : ∀ t ≤ H, s t ∩ A = r t
  constant : r H = D ∩ A → ∀ t ≤ H, s t = D

/-- Any prescription forces the cap test on a schedule agreeing with the
cover through the requested grade. -/
theorem Prescription.rootCap (h : Prescription P g row D A H r s)
    (high : g D < H) (agree : ∀ t ≤ g D, r t = b t) :
    RootCap g row D A b := by
  have eq (t) (ht : t ≤ g D) : b t = s t ∩ A :=
    (agree t ht).symm.trans (h.trace t (ht.trans high.le)).symm
  rcases h.legal.cap with cap | cap
  · exact .inl fun t ht => by rw [eq t ht, cap t ht]
  · exact .inr fun t ht => by rw [eq t ht, cap t ht]

/-- The constant H schedule, including the empty root case. -/
theorem Legal.prescribe_constant (root : Legal P g row (D ∩ A) r)
    (zero : ∀ W, g W = 0 ↔ W = ∅) (high : g D < H) (full : r H = D ∩ A) :
    Prescription P g row D A H r (fun t => if t ≤ H then D else ∅) := by
  have stay : Legal P g row D (fun _ => D) :=
    ⟨fun _ _ => rfl, fun _ => Subset.refl _, .inr (fun _ _ => rfl),
      Change.refl _, fun _ _ => Change.refl _⟩
  refine ⟨stay.truncate zero high.le, fun _ ht => ite_eq_right ht.not_ge, ?_,
    fun _ _ ht => ite_eq_left ht⟩
  intro t ht
  rw [ite_eq_left ht]
  exact Finset.Subset.antisymm (full ▸ root.subset ht)
    (by simpa only [root.positive 0 (by decide)] using root.subset (Nat.zero_le t))

/-- Finite scheduling in copying case (b). In the nonconstant case the
cap test chooses the input to Legal.lift. Only after lifting do we truncate. -/
theorem Legal.prescribe (root : Legal P g row (D ∩ A) r)
    (le : g (D ∩ A) ≤ g D) (zero : ∀ W, g W = 0 ↔ W = ∅)
    (whole : Legal P g row D (row D)) (lifts : ∀ W, W ⊆ D → Lifts P g W A)
    (high : g D < H) (agree : ∀ t ≤ g D, r t = b t) (cap : RootCap g row D A b) :
    ∃ s, Prescription P g row D A H r s := by
  by_cases full : r H = D ∩ A
  · exact ⟨_, root.prescribe_constant zero high full⟩
  have compatible : ∃ c, Permitted g row D c ∧ ∀ t ≤ g D, c t ∩ A = r t := by
    rcases cap with h | h
    · exact ⟨row D, .inl (fun _ _ => rfl), fun t ht => ((agree t ht).trans (h t ht)).symm⟩
    · exact ⟨fun _ => D, .inr (fun _ _ => rfl), fun t ht => ((agree t ht).trans (h t ht)).symm⟩
  obtain ⟨c, perm, compat⟩ := compatible
  obtain ⟨u, lift, _⟩ := root.lift le (zero D).mp whole lifts perm compat
  refine ⟨_, lift.legal.truncate zero high.le, fun _ ht => ite_eq_right ht.not_ge, ?_,
    fun h => (full h).elim⟩
  intro t ht
  rw [ite_eq_left ht, lift.trace]

end Finite

/-- Recover the finite departure times by taking the last occupied threshold.
For a root row bounded by H, agreement through H is pointwise equality. -/
theorem Prescription.times {X : Type} [DecidableEq X]
    {P : Finset X → Prop} {g : Finset X → ℕ} {row : Finset X → ℕ → Finset X}
    {D A : Finset X} {H : ℕ} {u : X → ℕ∞} {s : ℕ → Finset X}
    (h : Prescription P g row D A H (cut A u) s)
    (sub : A ⊆ D) (bound : ∀ x ∈ A, u x ≤ H) :
    ∃ d : X → ℕ, cut D (fun x => (d x : ℕ∞)) = s ∧
      (∀ x ∈ D, 0 < d x ∧ d x ≤ H) ∧ (∀ x ∈ A, (d x : ℕ∞) = u x) ∧
      ((∀ x ∈ A, u x = H) → ∀ x ∈ D, d x = H) := by
  let times (x : X) := (range (H + 1)).filter fun t => x ∈ s t
  let d (x : X) := (times x).sup id
  have upper {x t} (hx : x ∈ s t) : t ≤ H := by
    by_contra! ht
    rw [h.bounded t ht] at hx
    exact notMem_empty _ hx
  have reaches {x t} (hx : x ∈ s t) : t ≤ d x :=
    Finset.le_sup (f := id) (show t ∈ times x from
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (upper hx)), hx⟩)
  have last (x) (hx : x ∈ D) : x ∈ s (d x) := by
    have start : x ∈ s 0 := by rwa [h.legal.positive 0 (by decide)]
    have ne : (times x).Nonempty :=
      ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _), start⟩⟩
    obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_sup _ ne id
    change d x = t at e
    rw [e]
    exact (mem_filter.mp ht).2
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · funext t
    ext x
    rw [cut, Tables.mem_threshold, ENat.natCast_le_natCast]
    constructor
    · rintro ⟨hx, le⟩
      exact h.legal.subset le (last x hx)
    · intro hx
      have mem := h.legal.subset (Nat.zero_le t) hx
      rw [h.legal.positive 0 (by decide)] at mem
      exact ⟨mem, reaches hx⟩
  · intro x hx
    exact ⟨reaches (show x ∈ s 1 by rwa [h.legal.positive 1 le_rfl]), upper (last x hx)⟩
  · intro x hx
    have mem := last x (sub hx)
    have root : x ∈ cut A u (d x) := by
      rw [← h.trace _ (upper mem)]
      exact mem_inter.mpr ⟨mem, hx⟩
    refine le_antisymm (mem_filter.mp root).2 ?_
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp ((bound x hx).trans_lt (ENat.natCast_lt_top _)).ne
    have le := ENat.natCast_le_natCast.mp (ht.le.trans (bound x hx))
    have hit : x ∈ cut A u t := mem_filter.mpr ⟨hx, ht.le⟩
    rw [← h.trace t le] at hit
    exact ht.ge.trans (ENat.natCast_le_natCast.mpr (reaches (mem_inter.mp hit).1))
  · intro full x hx
    have all : cut A u H = D ∩ A := by
      rw [inter_eq_right.mpr sub]
      exact Finset.Subset.antisymm (filter_subset _ _)
        (fun y hy => mem_filter.mpr ⟨hy, (full y hy).ge⟩)
    exact le_antisymm (upper (last x hx)) (reaches (by rwa [h.constant all H le_rfl]))

section Transfer

variable {X : Type*} [DecidableEq X] {P Q : Finset X → Prop}
  {g f : Finset X → ℕ} {A : Finset X} {r : ℕ → Finset X}
  {row other : Finset X → ℕ → Finset X}

/-- Transfer a schedule on the common root to the requested block. Only
traces of the new closed sets on A are needed in the old system. -/
theorem Legal.onRoot (h : Legal P g row A r)
    (parts : ∀ E, Q E → P (A ∩ E))
    (grades : ∀ W, W ⊆ A → f W = g W)
    (entries : ∀ t ≤ g A, other A t = row A t) :
    Legal Q f other A r := by
  have transfer {B W : Finset X} (sub : B ⊆ A) (red : Change P g B W) :
      Change Q f B W := by
    refine ⟨red.1, fun U V hu hv uv eq fixed => ?_⟩
    have test := red.2 (parts U hu) (parts V hv) (inter_subset_inter_left uv)
    simp only [← inter_assoc, inter_eq_left.mpr sub,
      inter_eq_left.mpr (red.1.trans sub)] at test
    rw [grades _ (inter_subset_left.trans sub), grades _ (inter_subset_left.trans sub)] at eq
    exact test eq fixed
  have same := grades A (Subset.refl _)
  refine ⟨h.positive, h.nested, ?_, ?_, ?_⟩
  · rw [same]
    rcases h.cap with cap | cap
    · exact Or.inl fun t ht => (cap t ht).trans (entries t ht).symm
    · exact Or.inr cap
  · rw [same]
    exact transfer (Subset.refl _) h.start
  · rw [same]
    intro t ht
    have sub := h.subset (Nat.zero_le t)
    rw [h.positive 0 (by decide)] at sub
    exact transfer sub (h.step t ht)

end Transfer

namespace Round

variable {X I : Type} [DecidableEq X] [Preorder I] [IsDirectedOrder I]
  (c : Round X I)

/-- Necessity on an actual remainder follows by tracing the legal limiting cap. -/
theorem rootCap (i : I) (A : Finset X) :
    RootCap c.grade c.row (c.points i) A (cut (c.points i ∩ A) c.b) := by
  rcases (c.legal_b i).cap with cap | cap
  · exact .inl fun t ht => (Tables.threshold_trace _ _ _ _).trans
      (congrArg (· ∩ A) (cap t ht))
  · exact .inr fun t ht => (Tables.threshold_trace _ _ _ _).trans
      (congrArg (· ∩ A) (cap t ht))

/-- Above the root, one high cover captures all the limiting comparisons
through j at once. Every larger cover still works. -/
theorem high_cover (high : ∀ m, ∃ k, m < c.H k) (i : I) (j : ℕ) :
    ∃ k, i ≤ k ∧ j < c.H k ∧ ∀ l ≥ k, ∀ t ≤ j,
      cut (c.points i) (c.entry (c.points l)) t = cut (c.points i) c.b t := by
  obtain ⟨k, ik, _, hk, ha⟩ := c.approximate_high high i (c.points i) j j
    (fun _ hx => ⟨i,hx⟩)
  refine ⟨k, ik, hk, ?_⟩
  intro l kl t ht
  have le : (t : ℕ∞) ≤ j := ENat.natCast_le_natCast.mpr ht
  exact (Tables.threshold_cap le _ _).symm.trans
    ((Tables.threshold_congr (ha l kl) (t : ℕ∞)).trans
      (Tables.threshold_cap le _ _))

/-- Scheduling for copying case (b) on a directed system. The requested
block may have its own part, grade and row functions. Its intersection with
the system is represented by the root at i. -/
theorem prescribe {P : Finset X → Prop} {g : Finset X → ℕ}
    {row : Finset X → ℕ → Finset X} {D : Finset X} {i : I}
    (high : ∀ m, ∃ k, m < c.H k) (sub : c.points i ⊆ D)
    (parts : ∀ E, P E → c.part (c.points i ∩ E))
    (grades : ∀ W, W ⊆ c.points i → g W = c.grade W)
    (entries : ∀ t ≤ c.H i, row (c.points i) t = c.row (c.points i) t)
    (le : g (c.points i) ≤ g D) (zero : ∀ W, g W = 0 ↔ W = ∅)
    (whole : Legal P g row D (row D))
    (lifts : ∀ W, W ⊆ D → Lifts P g W (c.points i))
    (cap : RootCap g row D (c.points i) (cut (c.points i) c.b)) :
    ∃ k, i ≤ k ∧ g D < c.H k ∧
      (∀ t ≤ g D, cut (c.points i) (c.entry (c.points k)) t = cut (c.points i) c.b t) ∧
      ∃ s, Prescription P g row D (c.points i) (c.H k)
        (cut (c.points i) (c.entry (c.points k))) s ∧
        (c.row (c.points k) (c.H k) = c.points k → ∀ t ≤ c.H k, s t = D) := by
  obtain ⟨k, ik, hk, stable⟩ := c.high_cover high i (g D)
  have eq : D ∩ c.points i = c.points i := inter_eq_right.mpr sub
  have root : Legal P g row (D ∩ c.points i) (cut (c.points i) (c.entry (c.points k))) := by
    rw [eq]
    exact (c.restrict ik).onRoot parts grades entries
  obtain ⟨s, hs⟩ := root.prescribe (by rw [eq]; exact le) zero whole lifts hk
    (stable k le_rfl) cap
  refine ⟨k, ik, hk, stable k le_rfl, s, hs, fun full => hs.constant ?_⟩
  rw [eq]
  refine Finset.Subset.antisymm (filter_subset _ _) ?_
  intro x hx
  have mem : x ∈ c.row (c.points k) (c.H k) := full.symm ▸ c.grows ik hx
  exact mem_filter.mpr ⟨hx, (mem_filter.mp mem).2⟩

end Round

end VCSimpler.FO.Unsigned
