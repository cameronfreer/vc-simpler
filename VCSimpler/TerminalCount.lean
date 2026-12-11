module

public import VCSimpler.Determining
public import VCSimpler.ConcreteSpectrum

/-! # Countable terminal fibers from the two terminal alternatives -/

@[expose] public section

namespace VCSimpler.Reading

open FirstOrder TauCeti TauCeti.RelationalConfiguration Ordinal Set

abbrev Key (ξ : Ordinal.{0}) := (Σ n : ℕ, Chart (Fin n) ξ) ⊕ ℕ∞

def HasKey {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} (l : M → Stamp) : Key ξ → Prop
  | .inl ⟨_,C⟩ => ∃ xs, Occurs l C xs ∧ Determines l (range xs) ξ
  | .inr K => ExactAbove l ∅ (boundedClass ξ K)

theorem hasKey_iso {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]
    [Countable M] [Countable N] {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp}
    (u : Receiver ξ l) (v : Receiver ξ k) {s : Key ξ} (hs : HasKey l s) (ht : HasKey k s) :
    Nonempty (M ≃[chartLanguage] N) := by
  cases s with
  | inl seed =>
    rcases seed with ⟨n,C⟩
    obtain ⟨xs,src,hm⟩ := hs
    obtain ⟨ys,dst,hn⟩ := ht
    exact iso_of_determining u v C xs ys src dst hm hn
  | inr K => exact iso_of_grade_generic u v K hs ht

def TerminalAlternative (ξ : Ordinal.{0}) :=
  ∀ (c : BaseModel) (l : ℕ → Stamp), @Receiver ℕ c.val.toStructure ξ l →
    ¬ AtStage c (Order.succ ξ) → ∃ s : Key ξ, @HasKey ℕ c.val.toStructure ξ l s

theorem count_fiber {ξ : Ordinal.{0}} (hξ : ξ < ω₁) (alt : TerminalAlternative ξ) :
    (height ⁻¹' {ξ}).Countable := by
  classical
  have count (n : ℕ) := Chart.countable_at ξ hξ n
  let F := {q : BaseType // height q = ξ}
  let model (q : F) : BaseModel := q.val.out
  have eq (q : F) : last (model q) = ξ := by
    change height ⟦q.val.out⟧ = ξ
    rw [Quotient.out_eq,q.property]
  have status (q : F) : AtStage (model q) ξ ∧ ¬ AtStage (model q) (Order.succ ξ) :=
    eq q ▸ (last_spec (model q)).2
  let l (q : F) := (status q).1.choose
  have receives (q : F) : @Receiver ℕ (model q).val.toStructure ξ (l q) := (status q).1.choose_spec
  have key (q : F) := alt (model q) (l q) (receives q) (status q).2
  let code (q : F) := (key q).choose
  have inj : Function.Injective code := by
    intro p q same
    have iso := @hasKey_iso ℕ ℕ (model p).val.toStructure (model q).val.toStructure inferInstance inferInstance ξ
      (l p) (l q) (receives p) (receives q) (code p) (key p).choose_spec (same ▸ (key q).choose_spec)
    apply Subtype.ext
    rw [← Quotient.out_eq p.val,← Quotient.out_eq q.val]
    exact Quotient.sound (isoSetoid_apply.mpr iso : isoSetoid chartLanguage ℕ (model p).val (model q).val)
  exact countable_coe_iff.mp (inj.countable : Countable F)

theorem spectrum_of_terminal_alternatives (h : ∀ ξ < ω₁, TerminalAlternative ξ) :
    countableModelCount Coding.sentence = Cardinal.aleph 1 ∧ ¬ HasPerfectlyManyCountableModels Coding.sentence :=
  spectrum_of_countable_fibers (fun _ hξ => count_fiber hξ (h _ hξ))

end VCSimpler.Reading
