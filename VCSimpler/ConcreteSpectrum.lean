module

public import VCSimpler.GenericReceiver
public import VCSimpler.KnightDepth

/-! # Spectrum of the concrete sentence and the terminal-fiber obligation -/

public section

namespace VCSimpler

open FirstOrder FirstOrder.Language TauCeti TauCeti.RelationalConfiguration Reading
open Set Ordinal Cardinal

theorem base_types_uncountable : ¬ Countable BaseType := by
  intro hc
  obtain ⟨β,hβ,bound⟩ := (countable_univ (α := BaseType)).exists_lt_omega_one_forall_lt
    (fun q _ => height_countable q)
  obtain ⟨q,hq⟩ := height_cofinal β hβ
  exact (bound q trivial).not_ge hq

theorem spectrum_lower_bound : ℵ₁ ≤ countableModelCount Coding.sentence :=
  aleph_one_le_iff.mpr (lt_of_not_ge (fun h =>
    base_types_uncountable (countableModelCount_le_aleph0_iff.mp h).1))

theorem spectrum_of_countable_fibers (fibers : ∀ β < ω₁, (height ⁻¹' {β}).Countable) :
    countableModelCount Coding.sentence = ℵ₁ ∧ ¬ HasPerfectlyManyCountableModels Coding.sentence := by
  apply not_hasVaughtDichotomy_iff.mp
  intro dichotomy
  rcases hasVaughtDichotomy_iff.mp dichotomy with small | perfect
  · exact base_types_uncountable (countableModelCount_le_aleph0_iff.mp small).1
  · obtain nat | ⟨n,finite⟩ := hasPerfectlyManyCountableModels_iff.mp perfect
    · exact (spectrum_of_terminal_counts height_cofinal fibers).2
        ((hasPerfectlyManyCountableModels_inf_infiniteSentence_iff Coding.sentence).mpr nat)
    · obtain ⟨P,_,nonempty,subset,_⟩ := Setoid.hasPerfectAntichainOn_iff.mp finite
      obtain ⟨c,hc⟩ := nonempty
      let := c.toStructure
      have hinf := (Coding.realize_sentence.mp (mem_modelsOf.mp (subset hc))).1.1
      exact _root_.not_finite (Fin n)

end VCSimpler
