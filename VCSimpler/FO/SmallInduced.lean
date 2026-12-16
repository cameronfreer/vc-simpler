module

public import VCSimpler.FO.GraphInternalRank

/-! # Closing a small set under one-point matches at depth ω₁ -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open HubFormulas Cardinal TauCeti
open scoped Ordinal

variable {V : Type}

private theorem small_iUnion {ι : Type} {f : ι → Set V} (hi : #ι ≤ ℵ₁)
    (hf : ∀ i, #(f i) ≤ ℵ₁) : #(⋃ i, f i) ≤ ℵ₁ :=
  (mk_iUnion_le f).trans (Cardinal.mul_le_of_le aleph0_lt_aleph_one.le hi (ciSup_le' hf))

/-- Enlarge a prescribed set by representatives for every one-point extension
at depth ω₁, keeping the original tuple fixed. -/
theorem small_induced {V : Type} (G : SimpleGraph V)
    (few : letI := model G
           ∀ n : ℕ, #(Quotient (bfTupleSetoid lang (fun _ : Unit => V) (ω₁ : Ordinal.{0}) n)) ≤ ℵ₁)
    {A : Set V} (size : #A ≤ ℵ₁) :
    letI := model G
    ∃ S : Set V, #S ≤ ℵ₁ ∧ A ⊆ S ∧
      ∀ n (b : Fin n → S) (x : V), ∃ y : S,
        BFEquiv (L := lang) (ω₁ : Ordinal.{0}) (n+1) (Fin.snoc (Subtype.val ∘ b) x)
          (Fin.snoc (Subtype.val ∘ b) y.val) := by
  let := model G
  -- Only use classes realized by a tuple with this exact prefix.
  have representatives (n : ℕ) (a : Fin n → V) :
      ∃ W : Set V, #W ≤ ℵ₁ ∧ ∀ x : V, ∃ y ∈ W,
        BFEquiv (L := lang) (ω₁ : Ordinal.{0}) (n+1) (Fin.snoc a x) (Fin.snoc a y) := by
    let code (x : V) := Quotient.mk
      (bfTupleSetoid lang (fun _ : Unit => V) (ω₁ : Ordinal.{0}) (n+1)) ⟨(), Fin.snoc a x⟩
    choose rep eq using fun q : Set.range code => q.property
    have bound := (mk_set_le (Set.range code)).trans (few (n+1))
    refine ⟨Set.range rep, mk_range_le.trans bound, fun x => ?_⟩
    let q : Set.range code := ⟨code x, Set.mem_range_self x⟩
    exact ⟨rep q, Set.mem_range_self q, bfTupleSetoid_apply.mp (Quotient.exact (eq q).symm)⟩
  choose W bound witness using representatives
  let step (s : Set V) := s ∪ ⋃ n : ℕ, ⋃ b : Fin n → s, W n (Subtype.val ∘ b)
  let stage : ℕ → Set V := Nat.rec A (fun _ s => step s)
  have mono : Monotone stage := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have nat : #ℕ ≤ ℵ₁ := mk_nat.trans_le aleph0_lt_aleph_one.le
  have small (m : ℕ) : #↥(stage m) ≤ ℵ₁ := by
    induction m with
    | zero => exact size
    | succ m ih =>
      refine (mk_union_le _ _).trans (Cardinal.add_le_of_le aleph0_lt_aleph_one.le ih ?_)
      refine small_iUnion nat fun n => ?_
      have tuples : #(Fin n → stage m) ≤ ℵ₁ := by
        rw [mk_arrow, lift_id, lift_id, mk_fin]
        exact power_nat_le_max.trans (max_le ih aleph0_lt_aleph_one.le)
      exact small_iUnion tuples fun b => bound n (Subtype.val ∘ b)
  refine ⟨⋃ m, stage m, small_iUnion nat small, Set.subset_iUnion stage 0, ?_⟩
  intro n b x
  -- The prefix is finite, so one stage contains all its entries.
  choose k hk using fun i => Set.mem_iUnion.mp (b i).property
  obtain ⟨m, hm⟩ := (Set.finite_range k).bddAbove
  let a : Fin n → stage m := fun i => ⟨(b i).val, mono (hm (Set.mem_range_self i)) (hk i)⟩
  obtain ⟨y, hy, matchy⟩ := witness n (Subtype.val ∘ a) x
  have mem : y ∈ stage (m+1) := .inr (Set.mem_iUnion_of_mem n (Set.mem_iUnion_of_mem a hy))
  exact ⟨⟨y, Set.mem_iUnion_of_mem (m+1) mem⟩, matchy⟩

end VCSimpler.FO.TriangleGraph.Wide
