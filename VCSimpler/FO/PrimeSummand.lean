module

public import VCSimpler.FO.CenterHomogeneous
public import VCSimpler.FO.AuxiliaryAllSystemsUnused

/-! # Adjoining finitely many unused centers to a prime candidate -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language

/-- The old centers form an induced copy of the candidate, and the new
summand consists of exactly the unused centers. -/
theorem add_unused {M : Type} [lang.Structure M] [Countable M] (c : Candidate M) (k : ℕ) :
    ∃ _ : lang.Structure (M ⊕ Fin k), ∃ _ : Laws (M ⊕ Fin k),
      (Exceptional.unused (M ⊕ Fin k)).encard = k ∧
      Exceptional.unused (M ⊕ Fin k) = Set.range Sum.inr ∧
      ∃ e : M ↪[lang] (M ⊕ Fin k), ∀ x, e x = Sum.inl x := by
  obtain ⟨L, co, named, _⟩ := c
  obtain ⟨J, R, _, eq, emb⟩ := Cofinal.with_unused_embedding L (Fin k) co named
  refine ⟨J, R, ?_, eq, emb⟩
  rw [eq, Sum.inr_injective.encard_range]
  simp

end VCSimpler.FO.Auxiliary.PrimeModel
