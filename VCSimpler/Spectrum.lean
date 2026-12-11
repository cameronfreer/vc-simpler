module

public import TauCeti.ModelTheory.Counting.Vaught

public section

/-! # The spectrum target

TauCeti's infinite-tier reduction allows the construction to work throughout on
the fixed carrier ℕ. Its counting theorem recovers the full spectrum.
-/

open FirstOrder FirstOrder.Language Cardinal
open TauCeti TauCeti.RelationalConfiguration

namespace VCSimpler

variable {L : Language.{0, 0}} [L.IsRelational] [Countable (Σ n, L.Relations n)]

theorem refutesVaught_of_nat {φ : L.Sentenceω}
    (many : ¬ Countable (Quotient (isoSetoidOn ℕ φ)))
    (thin : ¬ (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOf φ)) :
    ¬ TauCeti.VaughtConjecture := by
  intro h
  exact (TauCeti.vaughtConjecture_iff_nat.mp h L φ).elim many thin

theorem spectrum_of_nat {φ : L.Sentenceω}
    (many : ¬ Countable (Quotient (isoSetoidOn ℕ φ)))
    (thin : ¬ (isoSetoid L ℕ).HasPerfectAntichainOn (modelsOf φ)) :
    countableModelCount (φ ⊓ L.infiniteSentence) = ℵ₁ ∧
      ¬ HasPerfectlyManyCountableModels (φ ⊓ L.infiniteSentence) := by
  apply TauCeti.not_hasVaughtDichotomy_iff.mp
  intro h
  exact ((TauCeti.hasVaughtDichotomy_inf_infiniteSentence_iff φ).mp h).elim many thin

end VCSimpler
