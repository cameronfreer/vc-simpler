module

public import VCSimpler.TerminalAlternative

/-! # Countable terminal fibers from the two terminal alternatives -/

@[expose] public section

namespace VCSimpler.Reading

open FirstOrder TauCeti TauCeti.RelationalConfiguration Ordinal Set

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

theorem count_fiber {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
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
  have key (q : F) := @terminal_key ℕ (model q).val.toStructure ξ (l q) (receives q) (status q).2
  let code (q : F) := (key q).choose
  have inj : Function.Injective code := by
    intro p q same
    have iso := @hasKey_iso ℕ ℕ (model p).val.toStructure (model q).val.toStructure inferInstance inferInstance ξ
      (l p) (l q) (receives p) (receives q) (code p) (key p).choose_spec (same ▸ (key q).choose_spec)
    apply Subtype.ext
    rw [← Quotient.out_eq p.val,← Quotient.out_eq q.val]
    exact Quotient.sound (isoSetoid_apply.mpr iso : isoSetoid chartLanguage ℕ (model p).val (model q).val)
  exact countable_coe_iff.mp (inj.countable : Countable F)

end VCSimpler.Reading
