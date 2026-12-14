module

public import VCSimpler.Interlevel
public import VCSimpler.ModelHeight
public import VCSimpler.GenericReceiver
public import TauCeti.ModelTheory.Counting.MinimallyUncountable

/-! # Knight matches imply TauCeti back-and-forth equivalence

Re-lifting the last block gives one back-and-forth move at each successor.
-/

public section

namespace VCSimpler.Reading

open TauCeti TauCeti.RelationalConfiguration Ordinal Coding

theorem high_matches (α : Ordinal.{0}) (c d : BaseModel)
    (hc : α ≤ height ⟦c⟧) (hd : α ≤ height ⟦d⟧) :
    bfEquivSetoid chartLanguage ℕ α c d := by
  obtain ⟨l,u⟩ := (atStage_iff c _).mpr hc
  obtain ⟨k,v⟩ := (atStage_iff d _).mpr hd
  apply bfEquivSetoid_apply.mpr
  apply @Match.depth ℕ ℕ c.val.toStructure d.val.toStructure α l k 0 Fin.elim0 Fin.elim0 u v
  exact ⟨0,Uniform.emptyChart,Fin.elim0,Fin.elim0,id,@names_empty ℕ c.val.toStructure _ _ u.1,@names_empty ℕ d.val.toStructure _ _ v.1,
    fun i => Fin.elim0 i,rfl,rfl⟩

open Cardinal Set

/-- All exceptions to a single depth-α class lie below height α. -/
theorem minimal_of_countable_fibers (terminal : ∀ β < ω₁, (height ⁻¹' {β}).Countable) :
    MinimallyUncountable sentence := by
  apply (minimallyUncountable_iff_concentratedAtBFLevels sentence).mpr
  constructor
  · apply concentratedAtBFLevels_iff.mpr
    intro α hα
    obtain ⟨q,hq⟩ := height_cofinal α hα
    induction q using Quotient.inductionOn with
    | _ d =>
      refine ⟨d.val,?_⟩
      have early := countable_preimage_Iio_of_lt_omega_one hα
        (fun o ho => terminal o (ho.trans hα))
      let forget : BaseType → Quotient (isoSetoid chartLanguage ℕ) :=
        Quotient.map Subtype.val (fun _ _ h => h)
      apply (early.image forget).mono
      rintro _ ⟨c,⟨hc,ne⟩,rfl⟩
      exact ⟨⟦(⟨c,hc⟩ : BaseModel)⟧,lt_of_not_ge fun h =>
        ne (high_matches α ⟨c,hc⟩ d h hq), rfl⟩
  · intro small
    obtain ⟨β,hβ,bound⟩ := (countable_univ (α := BaseType)).exists_lt_omega_one_forall_lt
      (fun q _ => height_countable q)
    obtain ⟨q,hq⟩ := height_cofinal β hβ
    exact (bound q trivial).not_ge hq

theorem thin_of_countable_fibers (terminal : ∀ β < ω₁, (height ⁻¹' {β}).Countable) :
    ¬ (isoSetoid chartLanguage ℕ).HasPerfectAntichainOn (modelsOf sentence) :=
  Setoid.isThinOn_iff.mp (minimallyUncountable_def.mp (minimal_of_countable_fibers terminal)).isThinOn

end VCSimpler.Reading

namespace VCSimpler
open TauCeti TauCeti.RelationalConfiguration Reading Set Ordinal Cardinal

theorem spectrum_of_countable_fibers (fibers : ∀ β < ω₁, (height ⁻¹' {β}).Countable) :
    countableModelCount Coding.sentence = ℵ₁ ∧ ¬ HasPerfectlyManyCountableModels Coding.sentence := by
  classical
  apply not_hasVaughtDichotomy_iff.mp
  intro dichotomy
  rcases hasVaughtDichotomy_iff.mp dichotomy with small | perfect
  · exact (minimallyUncountable_def.mp (minimal_of_countable_fibers fibers)).not_countable_quotient
      (countableModelCount_le_aleph0_iff.mp small).1
  · obtain nat | ⟨n,finite⟩ := hasPerfectlyManyCountableModels_iff.mp perfect
    · exact thin_of_countable_fibers fibers nat
    · obtain ⟨P,_,nonempty,subset,_⟩ := Setoid.hasPerfectAntichainOn_iff.mp finite
      obtain ⟨c,hc⟩ := nonempty
      let := c.toStructure
      have hinf := (Coding.realize_sentence.mp (mem_modelsOf.mp (subset hc))).1.1
      exact _root_.not_finite (Fin n)

end VCSimpler
