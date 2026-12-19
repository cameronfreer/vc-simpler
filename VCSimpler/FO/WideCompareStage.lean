module

public import VCSimpler.FO.ReadStage

/-! # Reading the current row in two graphs

The induction is in `WideCompareBase`. Importing `ReadStage` here also
exposes the single-graph specialization alongside the comparison.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideCompare

open FirstOrder Finset Ordinal TauCeti Survival Unsigned.System Unsigned.System.BlockMatch
open TriangleGraph.CutLift (Center)
open LabelRead (Allowed Suitable)
open scoped Classical TriangleGraph

attribute [local instance] LabelRead.decoded LabelRead.centerDec

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {A : Laws (Center G)} {B : Laws (Center H)}
  {p : ℕ → Center G} {q : ℕ → Center H}
  {c : A.order.Cofinal} {c' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {i n : ℕ} {a : Fin n → Center G} {b : Fin n → Center H}
  {F : Finset (Run p)} {U : Finset (Run q)}
  {α γ ξ : Ordinal.{0}}

/-- The allowed match preserves prior labels and the current values on
all remaining pairs, with independent bounds for the two systems. -/
theorem read_rows (hα : (system (l := A) c hp).IsHeight α)
    (hγ : (system (l := B) c' hq).IsHeight γ) (leα : ξ ≤ α) (leγ : ξ ≤ γ)
    (h : Depth (ξ+1) a b) (s : Suitable A p i a F) (t : Suitable B q i b U) :
    let S := system (l := A) c hp
    let T := system (l := B) c' hq
    ∃ d : BlockMatch S T, Allowed p q i a b d ∧ d.leftBlock = s.endBlock c hp ∧
      d.flip.leftBlock = t.endBlock c' hq ∧ Before ξ d ∧
      ∀ k, d.left k ∈ S.remaining ξ →
        S.b (S.remaining ξ) (d.left k) = T.b (T.remaining ξ) (d.right k) :=
  (read_labels hα hγ leα leγ).row h s t

end VCSimpler.FO.Auxiliary.WideCompare
