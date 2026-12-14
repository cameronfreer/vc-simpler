module

public import VCSimpler.FO.AuxiliaryRestriction

/-! # Finite amalgamation target for the auxiliary construction -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- The structures used at a fixed finite height. All facts are on the
unmarked stock, and all points belong to one of the retained sorts. -/
structure Good (h : ℕ) (A : Type) [lang.Structure A] : Prop where
  laws : FiniteLaws h A MapBlockLaws
  retained : ∀ a : A, Retained h a
  supported : ∀ {k} (r : lang.Relations k) (v : Fin k → A),
    RelMap r v → ⟨k, r⟩ ∈ unmarkedSymbols h

/-- One finite S5 step. The order parameters have already been placed.
The request may use fewer levels than the ambient finite structure. -/
def Amalgamation : Prop :=
  ∀ {h : ℕ} {A : Type} [Finite A] [lang.Structure A], Good h A →
    ∀ {I U X : Type} [Finite I] [Finite U] [Finite X] (q : ExtensionRequest I U X),
      q.Legal MapBlockLaws → q.height ≤ h →
      ∀ (u : U → A) (x : X → A), q.Ordered u →
        (∀ i, InSort (q.sort (.inl i)) (x i)) →
        q.root.Matches (Sum.elim (u ∘ q.old) x) →
        ∃ (B : Type) (_ : Finite B) (_ : lang.Structure B), Good h B ∧
          ∃ (e : A ↪[lang] B) (y : B), InSort (q.sort (.inr ())) y ∧
            q.full.Matches (Sum.elim (Sum.elim (e ∘ u) (e ∘ x)) (fun _ => y))

end VCSimpler.FO.Auxiliary.Construction
