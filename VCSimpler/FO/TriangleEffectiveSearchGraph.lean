module

public import VCSimpler.FO.HubFormulas
public import VCSimpler.FO.TriangleEffectiveSearchValidity

/-! # Effective search in the language of adjacency

Use `open scoped VCSimpler.FO.EffectiveSearch.Graph` for these symbol codes.
-/

@[expose] public section

namespace VCSimpler.FO.EffectiveSearch.Graph

open FirstOrder FirstOrder.Language HubFormulas

scoped instance functions : Encodable (Σ i, lang.Functions i) where
  encode v := nomatch v.2
  decode _ := none
  encodek v := nomatch v.2

scoped instance relations : Encodable (Σ i, lang.Relations i) where
  encode _ := 0
  decode n := if n = 0 then some ⟨2, adj⟩ else none
  encodek := by
    rintro ⟨n, r⟩
    change Rel n at r
    cases r
    rfl

/-- For any complete graph theory, explicit programs for logical validity
and axiom membership by semidecision give a decider on graph sentences. -/
@[instance_reducible]
def decider {T : lang.Theory} (v : Recognizer (∅ : lang.Theory)) (a : Nat.Partrec.Code)
    (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom) (h : T.IsComplete) :
    DecidablePred (fun φ : lang.Sentence => T ⊨ᵇ φ) :=
  fun φ => decidable_of_iff _ (searchAxioms_iff v a ha h φ)

end VCSimpler.FO.EffectiveSearch.Graph
