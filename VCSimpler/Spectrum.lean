module

public import VCSimpler.TerminalCount

/-! # The finite-profile counterexample to the infinitary Vaught conjecture -/

public section

namespace VCSimpler

open Cardinal TauCeti TauCeti.RelationalConfiguration

/-- At each countable depth one class contains all but countably many types. -/
theorem finite_profile_minimal : MinimallyUncountable Coding.sentence :=
  Reading.minimal_of_countable_fibers fun _ h => Reading.count_fiber h

/-- The sentence requesting exact reception of the minimal one-point donors
has exactly ℵ₁ countable isomorphism types and no nonempty perfect family of
pairwise nonisomorphic countable models. -/
theorem finite_profile_spectrum :
    countableModelCount Coding.sentence = ℵ₁ ∧
      ¬ HasPerfectlyManyCountableModels Coding.sentence :=
  spectrum_of_countable_fibers fun _ h => Reading.count_fiber h

/-- The concrete witness refutes TauCeti's perfect-set formulation for countable
relational languages and countable infinitary sentences. -/
theorem not_vaughtConjecture : ¬ TauCeti.VaughtConjecture :=
  fun conjecture => (not_hasVaughtDichotomy_iff.mpr finite_profile_spectrum)
    (vaughtConjecture_iff.mp conjecture chartLanguage Coding.sentence)

end VCSimpler
