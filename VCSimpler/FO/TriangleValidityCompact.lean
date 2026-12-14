module

public import TauCeti.Computability.RE
public import Mathlib.Topology.Compactness.Compact
import TauCeti.Computability.Primrec.FiniteSet

/-! # Effective compactness of Boolean tables

A local condition has a primitive recursive list of coordinates and a
primitive recursive test on binary integers. Compactness supplies a finite
refutation, and the union of the coordinate lists bounds its truth table.
-/

@[expose] public section

namespace VCSimpler.FO.GraphValidity

abbrev Table := ℕ → Bool

variable {α β : Type} [Primcodable α] [Primcodable β]

structure Local (P : α → Table → Prop) : Prop where
  test : PrimrecPred fun p : α × ℕ => P p.1 (Nat.testBit p.2)
  support : ∃ f : α → List ℕ, Primrec f ∧ ∀ a u v, (∀ i ∈ f a, u i = v i) → (P a u ↔ P a v)

namespace Local

variable {P Q : α → Table → Prop}

theorem bit {f : α → ℕ} (hf : Primrec f) : Local (fun a b => b (f a) = true) := by
  refine ⟨Primrec.eq.comp (Primrec.nat_testBit.comp Primrec.snd (hf.comp Primrec.fst))
    (Primrec.const true), fun a => [f a], Primrec.list_cons.comp hf (Primrec.const []), ?_⟩
  intro a u v h
  rw [h _ List.mem_cons_self]

theorem pure {p : α → Prop} (h : PrimrecPred p) : Local (fun a _ => p a) :=
  ⟨h.comp Primrec.fst, fun _ => [], Primrec.const _, fun _ _ _ _ => Iff.rfl⟩

theorem neg (h : Local P) : Local (fun a b => ¬P a b) := by
  obtain ⟨f, hf, hs⟩ := h.support
  exact ⟨h.test.not, f, hf, fun a u v e => not_congr (hs a u v e)⟩

theorem conj (h : Local P) (k : Local Q) : Local (fun a b => P a b ∧ Q a b) := by
  obtain ⟨f, hf, hs⟩ := h.support
  obtain ⟨g, hg, ht⟩ := k.support
  refine ⟨h.test.and k.test, fun a => f a ++ g a, Primrec.list_append.comp hf hg, ?_⟩
  intro a u v e
  exact and_congr (hs a u v fun i hi => e i (List.mem_append_left _ hi))
    (ht a u v fun i hi => e i (List.mem_append_right _ hi))

theorem congr (h : Local P) (e : ∀ a b, P a b ↔ Q a b) : Local Q :=
  (funext fun a => funext fun b => propext (e a b) : P = Q) ▸ h

theorem imp (h : Local P) (k : Local Q) : Local (fun a b => P a b → Q a b) :=
  (h.conj k.neg).neg.congr fun _ _ => by tauto

theorem iff (h : Local P) (k : Local Q) : Local (fun a b => P a b ↔ Q a b) :=
  ((h.imp k).conj (k.imp h)).congr fun _ _ => iff_iff_implies_and_implies.symm

theorem closed (h : Local P) (a : α) : IsClosed {u | P a u} := by
  obtain ⟨f, _, hs⟩ := h.support
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro u hu
  refine ⟨⋂ i ∈ (f a).toFinset, {v : Table | v i = u i}, ?_, ?_, ?_⟩
  · intro v hv hv'
    exact hu ((hs a u v fun i hi =>
      (show v i = u i from Set.mem_iInter₂.mp hv i (List.mem_toFinset.mpr hi)).symm).mpr hv')
  · apply isOpen_biInter_finset
    intro i _
    change IsOpen ((fun v : Table => v i) ⁻¹' {u i})
    exact (isOpen_discrete _).preimage (continuous_apply i)
  · exact Set.mem_iInter₂.mpr fun _ _ => rfl

private theorem finite_bits (s : Finset ℕ) (u : Table) :
    ∃ k ≤ Finset.equivBitIndices.symm s, ∀ i ∈ s, u i = k.testBit i := by
  refine ⟨Finset.equivBitIndices.symm (s.filter fun i => u i), ?_, ?_⟩
  · simp only [Finset.equivBitIndices_symm_apply]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  · intro i hi
    simp [Finset.equivBitIndices_symm_apply, hi]

/-- The parameters with no simultaneous solution of the local tests form
a recursively enumerable set. -/
theorem re_unsat {R : α × β → Table → Prop} (h : Local R) :
    REPred fun a => ¬ ∃ u, ∀ i, R (a, i) u := by
  classical
  obtain ⟨f, hf, hs⟩ := h.support
  let bound (p : α × List β) :=
    Finset.equivBitIndices.symm (p.2.flatMap fun i => f (p.1, i)).toFinset
  have hb : Primrec bound :=
    Primrec.equivBitIndices_symm_toFinset.comp (Primrec.list_flatMap Primrec.snd
      (hf.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂)
  let bad (p : α × List β) := ∀ k < bound p + 1, ∃ i ∈ p.2, ¬R (p.1, i) (Nat.testBit k)
  have ht : PrimrecPred bad := by
    have test : Primrec fun p : α × List β =>
        (List.range (bound p + 1)).all fun k =>
          p.2.any fun i => decide (¬R (p.1, i) (Nat.testBit k)) := by
      apply Primrec.list_all (Primrec.list_range.comp (Primrec.succ.comp hb))
      change Primrec fun p : (α × List β) × ℕ =>
        p.1.2.any fun i => decide (¬R (p.1.1, i) (Nat.testBit p.2))
      apply Primrec.list_any (Primrec.snd.comp Primrec.fst)
      change Primrec fun p : ((α × List β) × ℕ) × β =>
        decide (¬R (p.1.1.1, p.2) (Nat.testBit p.1.2))
      exact (h.test.not.comp (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        Primrec.snd).pair (Primrec.snd.comp Primrec.fst))).decide
    exact (Primrec.eq.comp test (Primrec.const true)).of_eq fun p => by simp [bad]
  apply (REPred.exists ht.computablePred.to_re).of_eq
  intro a
  constructor
  · rintro ⟨l, hl⟩ ⟨u, hu⟩
    obtain ⟨k, hk, he⟩ := finite_bits (l.flatMap fun i => f (a, i)).toFinset u
    obtain ⟨i, hi, hn⟩ := hl k (Nat.lt_succ_of_le hk)
    exact hn ((hs (a, i) u _ fun j hj => he j (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨i, hi, hj⟩))).mp (hu i))
  · intro hn
    by_contra! hall
    apply hn
    obtain ⟨u, hu⟩ := CompactSpace.iInter_nonempty
      (t := fun i => {u | R (a, i) u}) (fun i => h.closed (a, i)) (by
        intro s
        have hh := hall s.toList
        simp only [bad, not_forall, not_exists, not_and, not_not] at hh
        obtain ⟨k, _, hk⟩ := hh
        exact ⟨Nat.testBit k, Set.mem_iInter₂.mpr fun i hi => hk i (Finset.mem_toList.mpr hi)⟩)
    exact ⟨u, Set.mem_iInter.mp hu⟩

end Local

end VCSimpler.FO.GraphValidity
