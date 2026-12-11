module

public import VCSimpler.Spectrum
public import TauCeti.ModelTheory.Counting.Scattered.Thin

/-! # Counting and excluding a perfect family from Knight heights

For a fixed back-and-forth depth there are countably many early terminal
types. All models above a sufficiently high stage have matching empty roots.
TauCeti's scatteredness theorem turns these two facts into thinness.
-/

public section

open FirstOrder FirstOrder.Language Cardinal Ordinal Set
open TauCeti TauCeti.RelationalConfiguration

namespace VCSimpler

variable {L : Language.{0, 0}} [L.IsRelational] [Countable (Σ n, L.Relations n)]
  {φ : L.Sentenceω}

theorem spectrum_of_heights
    (height : Quotient (isoSetoidOn ℕ φ) → Ordinal.{0})
    (small : ∀ q, height q < ω₁)
    (cofinal : ∀ β < ω₁, ∃ q, β ≤ height q)
    (terminal : ∀ β < ω₁, (height ⁻¹' {β}).Countable)
    (highMatches : ∀ (α : Ordinal.{0}), α < ω₁ → ∃ β < ω₁, ∀ c d : modelsOf (V := ℕ) φ,
      β ≤ height ⟦c⟧ → β ≤ height ⟦d⟧ → bfEquivSetoid L ℕ α c d) :
    countableModelCount (φ ⊓ L.infiniteSentence) = ℵ₁ ∧
      ¬ HasPerfectlyManyCountableModels (φ ⊓ L.infiniteSentence) := by
  classical
  apply spectrum_of_nat
  · intro hcount
    obtain ⟨β, hβ, hb⟩ := (countable_univ (α := Quotient (isoSetoidOn ℕ φ))).exists_lt_omega_one_forall_lt
      (fun q _ => small q)
    obtain ⟨q, hq⟩ := cofinal β hβ
    exact (hb q trivial).not_ge hq
  · apply Setoid.isThinOn_iff.mp
    apply BFScattered.isThinOn
    apply bfScattered_iff.mpr
    intro α hα
    obtain ⟨β, hβ, hm⟩ := highMatches α hα
    let Early := {q : Quotient (isoSetoidOn ℕ φ) // height q < β}
    have : Countable Early := (countable_preimage_Iio_of_lt_omega_one hβ
      (fun o ho => terminal o (ho.trans hβ))).to_subtype
    let obs (c : modelsOf (V := ℕ) φ) : Option Early :=
      if hx : height ⟦c⟧ < β then some ⟨⟦c⟧, hx⟩ else none
    have same (c d : modelsOf (V := ℕ) φ) (he : obs c = obs d) : bfEquivSetoid L ℕ α c d := by
      by_cases hc : height ⟦c⟧ < β <;> by_cases hd : height ⟦d⟧ < β
      · have eq : (⟦c⟧ : Quotient (isoSetoidOn ℕ φ)) = ⟦d⟧ := by
          simp only [obs, dite_eq_left hc, dite_eq_left hd] at he
          exact congrArg Subtype.val (Option.some.inj he)
        exact isoSetoid_le_bfEquivSetoid α (Quotient.exact eq : isoSetoidOn ℕ φ c d)
      · simp [obs, hc, hd] at he
      · simp [obs, hc, hd] at he
      · exact hm c d (le_of_not_gt hc) (le_of_not_gt hd)
    let qmap (i : range obs) := Quotient.mk ((bfEquivSetoid L ℕ α).comap Subtype.val)
      i.property.choose
    apply Function.Surjective.countable (f := qmap)
    intro q
    induction q using Quotient.inductionOn with
    | _ c =>
      let i : range obs := ⟨obs c, c, rfl⟩
      exact ⟨i, Quotient.sound (same _ _ i.property.choose_spec)⟩

end VCSimpler
