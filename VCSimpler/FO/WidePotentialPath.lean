module

public import VCSimpler.FO.WidePotentialGraph
public import VCSimpler.FO.AuxiliaryCutFinish
public import VCSimpler.FO.ReadStage
public import VCSimpler.FO.GraphProcesses
public import VCSimpler.FO.EqualTerminalMatch

/-! # Potential isomorphism for path models on arbitrary carriers

The concrete continuation theorem supplies both halves of the strategy for
a fixed threshold isomorphism. The comparison also accepts a strategy
directly, allowing the order map to be part of the changing cut.
-/

@[expose] public section

namespace VCSimpler.FO.WidePotential

open FirstOrder FirstOrder.Language Auxiliary Auxiliary.CutLift Auxiliary.Survival
open Auxiliary.LabelRead
open TriangleGraph.CutLift (Center)
open TriangleGraph.Wide TauCeti Unsigned.System.Terminal
open scoped Classical TriangleGraph

attribute [local instance] decoded

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  (g : letI := HubFormulas.model G; V ⊨ graphTheory)
  (k : letI := HubFormulas.model H; W ⊨ graphTheory)
  (unused : unusedCount G = unusedCount H)

include g k unused

/-- Any strategy lifting survivor moves is sufficient. No enumeration of
either graph, either survivor system or either unused set is required. -/
theorem potential_of_strategy {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {s : Unsigned.System X} {t : Unsigned.System Y}
    (h : Strategy (Center G) (Center H) s t) (bf : BlockBF s t) :
    @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H) := by
  obtain ⟨a,left⟩ := TriangleGraph.decode_model Auxiliary.theory G g
  obtain ⟨b,right⟩ := TriangleGraph.decode_model Auxiliary.theory H k
  obtain ⟨m⟩ := centers ((Auxiliary.model_iff _).mp a) ((Auxiliary.model_iff _).mp b)
    h bf unused
  exact m.potential left right

variable [DecidableEq (Center G)] [DecidableEq (Center H)]
  {A : Laws (Center G)} {B : Laws (Center H)}
  (c : A.order.Cofinal) (d : B.order.Cofinal)
  {p : ℕ → Center G} {q : ℕ → Center H}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  (hp : MarkedPath p) (hq : MarkedPath q)
  (e : ThresholdIso A.order B.order)
  (bf : BlockBF (system (l := A) c hp) (system (l := B) d hq))

include c d hp hq e bf in
/-- The path comparison with a fixed threshold isomorphism. -/
theorem potential_of_thresholdIso :
    @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H) := by
  let h := Concrete.strategy (Concrete.continuation_exists A B c d hp hq e)
    (Concrete.continuation_exists B A d c hq hp e.symm)
  exact potential_of_strategy g k unused h bf

include c d hp hq e bf in
/-- Agreement of the empty tuples at every depth, including ordinals
above the heights of both survivor systems. -/
theorem all_depths_of_thresholdIso.{u} (ξ : Ordinal.{u}) :
    @BFEquiv HubFormulas.lang _ V W (HubFormulas.model G) (HubFormulas.model H)
      ξ 0 Fin.elim0 Fin.elim0 := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  obtain ⟨S,hs⟩ := (potential_of_thresholdIso g k unused c d hp hq e bf).exists_isTupleBFSystem
  exact hs.bfEquiv ξ hs.empty_mem

include c d hp hq e bf in
theorem process_eq_of_thresholdIso : graphProcess G = graphProcess H :=
  (graphProcess_eq_iff g).mpr ⟨g,potential_of_thresholdIso g k unused c d hp hq e bf⟩

include c d hp hq bf in
/-- Countability of the order sorts alone suffices to obtain the threshold map. -/
theorem potential_of_countable_orders [Countable (OrderPoint (Center G))]
    [Countable (OrderPoint (Center H))] :
    @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H) := by
  obtain ⟨f⟩ := A.order.exists_thresholdIso B.order
    ((A.order.tailCase_empty_iff.mpr c).trans (B.order.tailCase_empty_iff.mpr d).symm)
  exact potential_of_thresholdIso g k unused c d hp hq f bf

include e in
/-- The terminal row criterion supplies the block back-and-forth for
infinite survivor systems of any cardinalities. -/
theorem potential_of_grade_low [Infinite (Point A p)] [Infinite (Point B q)]
    {α : Ordinal.{0}}
    (hs : (system (l := A) c hp).IsHeight α) (ht : (system (l := B) d hq).IsHeight α)
    (grade : let s := system (l := A) c hp; let t := system (l := B) d hq
      s.K (s.remaining α) = t.K (t.remaining α))
    (low : LowAt (system (l := A) c hp) α ↔ LowAt (system (l := B) d hq) α) :
    @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H) :=
  potential_of_thresholdIso g k unused c d hp hq e (BlockBF.of_grade_low hs ht grade low)

end VCSimpler.FO.WidePotential
