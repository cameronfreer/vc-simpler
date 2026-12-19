module

public import VCSimpler.FO.WideStrategy
public import VCSimpler.FO.WidePotentialPath
public import VCSimpler.FO.WideInvariant
public import VCSimpler.FO.WideCount

/-! # Classifying graph processes with infinitely many survivors

Different carriers can have nonisomorphic order sorts. The strategy
extends the order correspondence as each finite diagram is played.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder TauCeti Ordinal Auxiliary Auxiliary.Survival TriangleGraph TriangleGraph.Wide
open TriangleGraph.CutLift (Center)
open Unsigned.System.Terminal
open scoped Classical TriangleGraph ENat

attribute [local instance] LabelRead.decoded LabelRead.centerDec

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : letI := HubFormulas.model G; V ⊨ graphTheory)
    (k : letI := HubFormulas.model H; W ⊨ graphTheory)
    {A : Auxiliary.Laws (Center G)} {B : Auxiliary.Laws (Center H)}
    {c : A.order.Cofinal} {d : B.order.Cofinal}
    {p : ℕ → Center G} {q : ℕ → Center H}
    {hp : MarkedPath p} {hq : MarkedPath q} {α β : Ordinal.{0}}

include g k in
/-- A back-and-forth on blocks lifts without restrictions on the order types. -/
theorem WidePotential.lift_blocks (unused : unusedCount G = unusedCount H)
    (bf : WidePotential.BlockBF (system (l := A) c hp) (system (l := B) d hq)) :
    @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H) :=
  WidePotential.potential_of_strategy g k unused
    (WideOrder.strategy (A := A) (B := B) c d hp hq) bf

include g k in
/-- For infinite systems the four invariants classify realized Scott processes,
including those with no countable representative. -/
theorem TriangleGraph.Wide.process_eq_iff_terminal [Infinite (Point A p)] [Infinite (Point B q)]
    (hs : (system (l := A) c hp).IsHeight α) (ht : (system (l := B) d hq).IsHeight β) :
    let s := system (l := A) c hp
    let t := system (l := B) d hq
    graphProcess G = graphProcess H ↔ α = β ∧ unusedCount G = unusedCount H ∧
      s.K (s.remaining α) = t.K (t.remaining β) ∧ (LowAt s α ↔ LowAt t β) := by
  refine ⟨invariants_of_process_eq hs ht g,?_⟩
  rintro ⟨rfl,unused,grade,low⟩
  exact (graphProcess_eq_iff g).mpr ⟨g,WideCount.pathClassification g k unused c d hp hq hs ht grade low⟩

end VCSimpler.FO
