module

public import VCSimpler.FO.UnsignedCode

/-! # The factorial presentation of S3

A padded representation has (n+1)! places. The cardinality formula on
vertex restrictions recovers every absence count, including the multiplicity
of places left unused by the entire family. -/

@[expose] public section

namespace VCSimpler.FO.Supports.Block

open Finset

variable {X V : Type*} [DecidableEq X] [DecidableEq V]
  {n : ℕ} {s : X → Finset V} {F A : Finset X} {P : Finset (Finset X)} {W : Finset V}

omit [DecidableEq X] in
/-- The local size check in S3 catches any n+1 edges of a light family.
This argument works before choosing padding places. -/
theorem bound_of_trace_bound (width : ∀ x ∈ F, (s x).card = n * Nat.factorial n)
    (check : ∀ T ⊆ F.biUnion s, T.card ≤ (n + 1) * (n * Nat.factorial n) →
      (trace s F T).card ≤ n) : F.card ≤ n := by
  by_contra! large
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt large)
  have small : (A.biUnion s).card ≤ (n + 1) * (n * Nat.factorial n) := by
    refine card_biUnion_le.trans ?_
    rw [sum_congr rfl (fun x hx => width x (sub hx)), sum_const, smul_eq_mul, size]
  have h := check _ (biUnion_subset_biUnion_of_subset_left s sub) small
  have := (card_le_card (subset_closure sub)).trans h
  omega

/-- Every part is the restriction to its own vertex union. -/
theorem part_iff_trace {r : Rule} (b : Block n s F P W r) (A : Finset X) :
    A ∈ P ↔ ∃ T ⊆ W, trace s F T = A := by
  constructor
  · intro ha
    refine ⟨A.biUnion s, biUnion_subset.mpr (fun x hx => b.places x (b.inside A ha hx)), ?_⟩
    exact Finset.Subset.antisymm (b.closure_le ha (Subset.refl _)) (subset_closure (b.inside A ha))
  · rintro ⟨T, _, rfl⟩
    exact b.trace_part T

/-- Closing a subfamily keeps its vertex union. On sizes at most n the
factorial formula is strictly increasing, so equality detects closure. -/
private theorem part_of_card_union (bound : F.card ≤ n) (places : ∀ x ∈ F, s x ⊆ W)
    (traces : ∀ T ⊆ W, trace s F T ∈ P)
    (sizes : ∀ B ∈ P, (B.biUnion s).card = Nat.factorial (n + 1) - Nat.factorial (n + 1 - B.card))
    (sub : A ⊆ F)
    (eq : (A.biUnion s).card = Nat.factorial (n + 1) - Nat.factorial (n + 1 - A.card)) :
    A ∈ P := by
  have hc : closure s F A ∈ P :=
    traces _ (biUnion_subset.mpr fun x hx => places x (sub hx))
  by_contra ha
  have lt : A.card < (closure s F A).card := card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨subset_closure sub, fun e => ha (e.symm ▸ hc)⟩)
  have le : (closure s F A).card ≤ n := (card_le_card (filter_subset _ F)).trans bound
  have h := sizes _ hc
  rw [union_closure sub, eq] at h
  have strict : Nat.factorial (n + 1 - (closure s F A).card) < Nat.factorial (n + 1 - A.card) :=
    Nat.factorial_lt_of_lt (by omega) (by omega)
  have := Nat.factorial_le (Nat.sub_le (n + 1) A.card)
  omega

/-- Among arbitrary subfamilies of a represented block, precisely the parts
satisfy the union formula. -/
theorem part_iff_card_union (b : Block n s F P W .factorial) (sub : A ⊆ F) :
    A ∈ P ↔ (A.biUnion s).card = Nat.factorial (n + 1) - Nat.factorial (n + 1 - A.card) :=
  ⟨b.card_union, part_of_card_union b.bound b.places (fun T _ => b.trace_part T)
    (fun _ h => b.card_union h) sub⟩

/-- Group the places outside a union by the exact set of edges omitting them. -/
private theorem counts_of_card_union (padded : W.card = Nat.factorial (n + 1))
    (places : ∀ x ∈ F, s x ⊆ W) (inside : ∀ A ∈ P, A ⊆ F)
    (valid : ∀ v ∈ W, absent s F v ∈ P)
    (sizes : ∀ A ∈ P, (A.biUnion s).card = Nat.factorial (n + 1) - Nat.factorial (n + 1 - A.card)) :
    Rule.factorial.Counts P n (mult s F W) := by
  intro A ha
  have sub : A.biUnion s ⊆ W := biUnion_subset.mpr fun x hx => places x (inside A ha hx)
  have group : (W.filter fun v => absent s F v ∈ insert A (P.filter (A ⊂ ·))) =
      W \ A.biUnion s := by
    ext v
    simp only [mem_filter, mem_insert, mem_sdiff]
    refine and_congr_right fun hv => ?_
    rw [and_iff_right (valid v hv), eq_comm, ← le_iff_eq_or_lt]
    simp only [Finset.subset_iff, absent, mem_filter, mem_biUnion, not_exists, not_and]
    exact ⟨fun h x hx => (h hx).2, fun h x hx => ⟨inside A ha hx, h x hx⟩⟩
  rw [← sum_insert (show A ∉ P.filter (A ⊂ ·) by simp)]
  unfold mult
  rw [sum_card_fiberwise_eq_card_filter, group, card_sdiff_of_subset sub, padded, sizes A ha]
  exact Nat.sub_sub_self (Nat.factorial_le (Nat.sub_le _ _))

/-- The padded S3 conditions suffice. In particular no separate assumptions
about singletons, intersections, distinct supports or absence counts are needed. -/
theorem of_factorial (bound : F.card ≤ n) (padded : W.card = Nat.factorial (n + 1))
    (places : ∀ x ∈ F, s x ⊆ W) (width : ∀ x ∈ F, (s x).card = n * Nat.factorial n)
    (parts : ∀ A, A ∈ P ↔ ∃ T ⊆ W, trace s F T = A)
    (sizes : ∀ A ∈ P, (A.biUnion s).card = Nat.factorial (n + 1) - Nat.factorial (n + 1 - A.card)) :
    Block n s F P W .factorial := by
  have traces (T) (ht : T ⊆ W) : trace s F T ∈ P := (parts _).mpr ⟨T, ht, rfl⟩
  have inside (A) (ha : A ∈ P) : A ⊆ F := by
    obtain ⟨T, _, rfl⟩ := (parts A).mp ha
    exact filter_subset _ _
  have valid (v) (_ : v ∈ W) : absent s F v ∈ P := by
    refine (parts _).mpr ⟨W.erase v, erase_subset _ _, ?_⟩
    ext x
    simp only [mem_trace, subset_erase, absent, mem_filter]
    exact and_congr_right fun hx => and_iff_right (places x hx)
  refine ⟨bound, ?_, ?_, ?_, inside, ?_, places, valid,
    counts_of_card_union padded places inside valid sizes⟩
  · refine (parts _).mpr ⟨W, Subset.refl _, ?_⟩
    ext x
    exact mem_trace.trans (and_iff_left_of_imp (places x))
  · exact part_of_card_union bound places traces sizes (empty_subset _) (by simp)
  · intro x hx
    apply part_of_card_union bound places traces sizes (singleton_subset_iff.mpr hx)
    simp [width x hx, Nat.factorial_succ, Nat.succ_mul]
  · intro A ha B hb
    obtain ⟨T, ht, rfl⟩ := (parts A).mp ha
    obtain ⟨U, _, rfl⟩ := (parts B).mp hb
    refine (parts _).mpr ⟨T ∩ U, inter_subset_left.trans ht, ?_⟩
    ext x
    simp only [mem_trace, subset_inter_iff, mem_inter]
    tauto

/-- S3 in terms of vertex restrictions and cardinalities alone. -/
theorem factorial_iff :
    Block n s F P W .factorial ↔
      F.card ≤ n ∧ W.card = Nat.factorial (n + 1) ∧
      (∀ x ∈ F, s x ⊆ W) ∧ (∀ x ∈ F, (s x).card = n * Nat.factorial n) ∧
      (∀ A, A ∈ P ↔ ∃ T ⊆ W, trace s F T = A) ∧
      ∀ A ∈ P, (A.biUnion s).card = Nat.factorial (n + 1) - Nat.factorial (n + 1 - A.card) :=
  ⟨fun b => ⟨b.bound, b.card_places, b.places, fun _ hx => b.card_support hx,
    b.part_iff_trace, fun _ ha => b.card_union ha⟩,
    fun ⟨bound, padded, places, width, parts, sizes⟩ =>
      of_factorial bound padded places width parts sizes⟩

end VCSimpler.FO.Supports.Block
