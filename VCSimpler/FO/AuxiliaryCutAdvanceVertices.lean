module

public import VCSimpler.FO.AuxiliaryCutLiftConcrete
public import VCSimpler.FO.AuxiliaryStableMatchDiagram

/-! # Matching the enlarged vertex sets at the end of a cut

An extension of a block match assigns one common new index to each old
pair of survivors. Synchronizing the representatives on both sides makes
the old edges literally the corresponding subfamily at every later level.
Thus any incidence match of the enlarged families works on the old edges.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.CutLift.Concrete.Core

open FirstOrder FirstOrder.Language Finset
open scoped Classical
open Survival Survival.StableMatch Unsigned.System

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ℕ → (P : Set M) → (P → N) → Prop}
  (C : Core A B c d hp hq e)
  (m : BlockMatch (system (l := A) c hp) (system (l := B) d hq))
  (le : C.block ≤ m) (r : Fin m.size → Run p) (t : Fin m.size → Run q)
  (hr : ∀ x, point A (r x) = m.left x) (ht : ∀ x, point B (t x) = m.right x)

include le hr ht

/-- The same inclusion of indices witnesses both edge identities, uniformly
from some level onward. The old match may be empty. -/
theorem eventually_subfamily :
    ∃ u : Fin C.block.size ↪ Fin m.size, ∃ j, ∀ i ≥ j, ∀ x,
      edges C.r i x = edges r i (u x) ∧ edges C.t i x = edges t i (u x) := by
  have sub (x : Fin C.block.size) :
      ∃ y, m.left y = C.block.left x ∧ m.right y = C.block.right x :=
    le (show C.block.rel (C.block.left x) (C.block.right x) from ⟨x,rfl,rfl⟩)
  choose u left right using sub
  have inj : Function.Injective u := by
    intro x y eq
    exact C.block.left.injective ((left x).symm.trans ((congrArg m.left eq).trans (left y)))
  obtain ⟨a,ha⟩ := synchronize C.r r C.hr hr
  obtain ⟨b,hb⟩ := synchronize C.t t C.ht ht
  exact ⟨⟨u,inj⟩,max a b,fun i hi x =>
    ⟨ha i (le_trans (le_max_left _ _) hi) x (u x) (left x).symm,
     hb i (le_trans (le_max_right _ _) hi) x (u x) (right x).symm⟩⟩

/-- Once the representatives have merged, no particular choice of the
enlarged vertex equivalence is necessary. -/
theorem advance_vertices_of_carries :
    ∃ j, ∀ i ≥ j,
      (∀ top : ↥(places r i) ≃ ↥(places t i),
        Carries (edges r i) (edges t i) top → Carries (edges C.r i) (edges C.t i) top) ∧
      (places C.r i : Set M) ⊆ (places r i : Set M) ∧
      (places C.t i : Set N) ⊆ (places t i : Set N) := by
  obtain ⟨u,j,h⟩ := C.eventually_subfamily m le r t hr ht
  refine ⟨j,fun i hi => ⟨?_,?_,?_⟩⟩
  · intro top big
    constructor
    intro x a
    rw [(h i hi x).1,(h i hi x).2]
    exact big.inc (u x) a
  · apply coe_subset.mpr
    apply biUnion_subset.mpr
    intro x _
    rw [(h i hi x).1]
    exact subset_biUnion_of_mem _ (mem_univ _)
  · apply coe_subset.mpr
    apply biUnion_subset.mpr
    intro x _
    rw [(h i hi x).2]
    exact subset_biUnion_of_mem _ (mem_univ _)

/-- The two realizations and both incidence statements at one common
level, for use in the last transition of the continued diagram. -/
theorem advance_vertices_realized :
    ∃ j, ∀ i ≥ j, ∃ (P : UnsignedCode.Data (Fin m.size)) (top : ↥(places r i) ≃ ↥(places t i)),
      Realized A (i+1) P (edges r i) (places r i) ∧
      Realized B (i+1) P (edges t i) (places t i) ∧
      Carries (edges r i) (edges t i) top ∧
      Carries (edges C.r i) (edges C.t i) top ∧
      (places C.r i : Set M) ⊆ (places r i : Set M) ∧
      (places C.t i : Set N) ⊆ (places t i : Set N) := by
  obtain ⟨a,ha⟩ := C.advance_vertices_of_carries m le r t hr ht
  obtain ⟨b,hb⟩ := onMatch c d hp hq m r t hr ht
  refine ⟨max a b,fun i hi => ?_⟩
  obtain ⟨all,sl,sr⟩ := ha i (le_trans (le_max_left _ _) hi)
  obtain ⟨P,L,R,top,big⟩ := hb i (le_trans (le_max_right _ _) hi)
  exact ⟨P,top,L,R,big,all top big,sl,sr⟩

/-- At every sufficiently late level there is a vertex bijection for the
enlarged block preserving the incidences of all the old edge images. -/
theorem advance_vertices :
    ∃ j, ∀ i ≥ j, ∃ top : ↥(places r i) ≃ ↥(places t i),
      Carries (edges r i) (edges t i) top ∧
      (∀ x : Fin C.block.size, ∀ a : ↥(places r i),
        a.val ∈ edges C.r i x ↔ (top a).val ∈ edges C.t i x) ∧
      (places C.r i : Set M) ⊆ (places r i : Set M) ∧
      (places C.t i : Set N) ⊆ (places t i : Set N) := by
  obtain ⟨j,h⟩ := C.advance_vertices_realized m le r t hr ht
  refine ⟨j,fun i hi => ?_⟩
  obtain ⟨_,top,_,_,big,small,sl,sr⟩ := h i hi
  exact ⟨top,big,small.inc,sl,sr⟩

/-- At the last transition we can choose the enlarged vertex match before
the preceding one. This supplies the incidence and support hypotheses of
`StepData.matches_succ` for every incoming match on the old block. -/
theorem advance_vertices_step :
    ∃ j, ∀ i ≥ j,
      ∃ (P : UnsignedCode.Data (Fin C.block.size)) (Q : UnsignedCode.Data (Fin m.size))
        (top : ↥(places r (i+1)) ≃ ↥(places t (i+1))),
        ∀ f : ↥(places C.r i) ≃ ↥(places C.t i), Carries (edges C.r i) (edges C.t i) f →
          StepData A B C.r C.t P Q (edges r (i+1)) (edges t (i+1)) i f top := by
  obtain ⟨j,h⟩ := C.advance_vertices_realized m le r t hr ht
  refine ⟨max C.height j,fun i hi => ?_⟩
  obtain ⟨P,src,dst⟩ := C.stable i (le_trans (le_max_left _ _) hi)
  obtain ⟨Q,top,L,R,big,small,sl,sr⟩ :=
    h (i+1) ((le_trans (le_max_right _ _) hi).trans (Nat.le_succ _))
  refine ⟨P,Q,top,fun f hf => ⟨hp,hq,src,dst,hf,L,R,big,small,?_,?_⟩⟩
  · exact fun x => (subset_biUnion_of_mem (edges C.r (i+1)) (mem_univ x)).trans
      (coe_subset.mp sl)
  · exact fun x => (subset_biUnion_of_mem (edges C.t (i+1)) (mem_univ x)).trans
      (coe_subset.mp sr)

end VCSimpler.FO.Auxiliary.CutLift.Concrete.Core
