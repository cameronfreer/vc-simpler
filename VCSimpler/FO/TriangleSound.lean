module

public import VCSimpler.FO.TriangleInterpretation

/-! # Soundness of triangle tests on the decoded centers -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.T2

open FirstOrder FirstOrder.Language HubFormulas

variable {L : Language.{0,0}} [∀ n, Encodable (L.Relations n)]

/-- Expanding distinct entries restores the equality pattern of the literal
and leaves exactly those entries as the arguments of its test. -/
private theorem realize_expand {V : Type} (G : SimpleGraph V) (p : TestIndices.Atom L)
    (w : Fin p.arity → V) (hw : Function.Injective w) :
    letI := model G
    (literal p.symbol p.sign).Realize (p.pattern.expand w) ↔
      (test p.arity_le_size).Realize w := by
  let := model G
  rw [realize_literal]
  unfold TestIndices.Atom.ofTuple TestIndices.arguments
  rw [TestIndices.pattern_expand p.pattern hw]
  exact Iff.of_eq (congrArg (test p.arity_le_size).Realize (p.pattern.extract_expand w))

variable [L.IsRelational] {V : Type}

/-- Every witnessed pattern reports the correct sign in the decoded structure. -/
theorem sound (S : L.Theory) (G : SimpleGraph V) :
    letI := model G
    letI := decode L G
    V ⊨ axioms S → Sound G (onCenters (Subtype.val : {a // Owner G a} → V)
      (reports L {a // Owner G a})) := by
  let := model G
  let := decode L G
  rw [Theory.model_iff]
  intro h k _ c a b pat
  refine ⟨fun i => ⟨c i, (pat.2.1 i).1⟩, rfl, ?_⟩
  intro p size
  subst k
  let w := c ∘ Fin.castLE p.arity_le_size
  have inj : Function.Injective w := pat.1.comp (Fin.castLE_injective _)
  have lit := (realize_expand G p w inj).mpr
    ((realize_test G w p.arity_le_size).mpr ⟨c, a, b, pat, fun _ => rfl⟩)
  have ex := (realize_exclusive G p.symbol).mp (h _ (.inl ⟨_, p.symbol, rfl⟩))
    (p.pattern.expand w) (fun _ => (pat.2.1 _).1)
  change (literal p.symbol true).Realize (p.pattern.expand w) ↔ p.sign = true
  cases hs : p.sign <;> rw [hs] at lit
  · exact iff_of_false (fun pos => ex.mp pos lit) Bool.false_ne_true
  · exact iff_of_true lit rfl

end VCSimpler.FO.TriangleGraph.T2
