module

public import Mathlib.ModelTheory.Topology.Types
-- Mathlib currently keeps the compactness instance for complete types private.
import all Mathlib.ModelTheory.Topology.Types

/-! # Weak refinement in a countable space of complete types -/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language

/-- Above any starting index there is a refinement whose further refinements
have pairwise compatible type requirements. -/
theorem weak_refinement {L : Language.{0,0}} {T : L.Theory} {α : Type}
    [Countable (T.CompleteType α)] {ι : Type} [Preorder ι]
    (s : ι → Set (T.CompleteType α)) (closed : ∀ i, IsClosed (s i))
    (nonempty : ∀ i, (s i).Nonempty) (mono : Antitone s) (i : ι) :
    ∃ j, i ≤ j ∧ ∀ k l, j ≤ k → j ≤ l → (s k ∩ s l).Nonempty := by
  classical
  have : Nonempty (T.CompleteType α) := ⟨(nonempty i).choose⟩
  obtain ⟨p, onto⟩ := exists_surjective_nat (T.CompleteType α)
  by_contra fail
  -- If every refinement retained p n, it would witness all the intersections above j.
  have step (n : ℕ) (j : Set.Ici i) :
      ∃ k : Set.Ici i, j.val ≤ k.val ∧ p n ∉ s k.val := by
    by_contra stuck
    have keep (k : ι) (hk : j.val ≤ k) : p n ∈ s k :=
      Classical.byContradiction fun miss => stuck ⟨⟨k, j.property.trans hk⟩, hk, miss⟩
    exact fail ⟨j.val, j.property, fun k l hk hl => ⟨p n, keep k hk, keep l hl⟩⟩
  choose next le avoid using step
  let c : ℕ → Set.Ici i := Nat.rec ⟨i, le_rfl⟩ next
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => s (c n).val) (fun n => mono (le n (c n))) (fun _ => nonempty _)
    (closed _).isCompact (fun _ => closed _)
  obtain ⟨n, rfl⟩ := onto q
  exact avoid n (c n) (Set.mem_iInter.mp hq (n + 1))

end VCSimpler.FO
