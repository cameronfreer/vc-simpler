module

public import VCSimpler.FO.TriangleErasure
public import TauCeti.ModelTheory.BackAndForth.PotentialIso
public import Mathlib.SetTheory.Cardinal.Arithmetic
import VCSimpler.FO.TriangleThinness

/-! # Counting graph models in a potential-isomorphism class

Potential isomorphism restricts the family of models. Both spectra identify
graphs only when there is an actual graph isomorphism between them.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas TauCeti Cardinal

/-- Models of `T` potentially isomorphic to the representative `G`. -/
def GraphClass {X : Type} (T : lang.Theory) (G : SimpleGraph X) {Y : Type}
    (H : SimpleGraph Y) : Prop :=
  @Theory.Model lang Y (model H) T ∧ @PotentialIso lang Y X (model H) (model G)

/-- Transport membership to an isomorphic graph on another carrier. -/
theorem GraphClass.of_iso {X V Y : Type} {T : lang.Theory} {G : SimpleGraph X}
    {H : SimpleGraph V} {K : SimpleGraph Y} (h : GraphClass T G H) (e : K ≃g H) :
    GraphClass T G K := by
  let := model K
  let := model H
  let := model G
  obtain ⟨i⟩ := (NatModel.model_equiv_iff K H).mpr ⟨e⟩
  exact ⟨(StrongHomClass.elementarilyEquivalent i).theory_model_iff.mpr h.1,
    i.potentialIso.trans h.2⟩

/-- All graph models of `T` on `Y`, up to graph isomorphism. -/
abbrev GraphTheoryTypes (T : lang.Theory) (Y : Type) :=
  Quotient (Erasure.isoSetoid T Y)

/-- Restrict ordinary graph isomorphism to the potential-isomorphism class of `G`. -/
def graphClassSetoid {X : Type} (T : lang.Theory) (G : SimpleGraph X) (Y : Type) :
    Setoid {H : SimpleGraph Y // GraphClass T G H} :=
  Setoid.comap (fun H => ⟨H.val, H.property.1⟩) (Erasure.isoSetoid T Y)

/-- Graph isomorphism types in a single potential-isomorphism class. -/
abbrev GraphTypes {X : Type} (T : lang.Theory) (G : SimpleGraph X) (Y : Type) :=
  Quotient (graphClassSetoid T G Y)

/-- Forgetting the potential-isomorphism condition preserves distinct graph types. -/
theorem graphTypes_le_graphTheoryTypes {X : Type} (T : lang.Theory) (G : SimpleGraph X)
    (Y : Type) : #(GraphTypes T G Y) ≤ #(GraphTheoryTypes T Y) := by
  let forget : GraphTypes T G Y → GraphTheoryTypes T Y :=
    Quotient.map' (fun H => ⟨H.val, H.property.1⟩) (fun _ _ h => h)
  apply mk_le_of_injective (f := forget)
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro H K h
  have iso : Nonempty (H.val ≃g K.val) := Quotient.exact h
  exact Quotient.sound iso

/-- There are at most `2 ^ #Y` adjacency relations on an infinite carrier `Y`. -/
theorem graphTheoryTypes_le (T : lang.Theory) (Y : Type) [Infinite Y] :
    #(GraphTheoryTypes T Y) ≤ 2 ^ #Y := by
  calc
    #(GraphTheoryTypes T Y) ≤ #{H : SimpleGraph Y // Erasure.Satisfies H T} := mk_quotient_le
    _ ≤ #(SimpleGraph Y) := mk_subtype_le _
    _ ≤ #(Y → Y → Prop) := mk_le_of_injective SimpleGraph.adj_injective
    _ = 2 ^ #Y := by
      rw [← power_def, ← power_def, mk_Prop, ← Cardinal.power_mul, mul_eq_self (aleph0_le_mk Y)]

/-- A maximal potential-isomorphism class gives the full theory a maximal spectrum. -/
theorem graphTheoryTypes_max {X Y : Type} [Infinite Y] {T : lang.Theory} {G : SimpleGraph X}
    (h : #(GraphTypes T G Y) = 2 ^ #Y) : #(GraphTheoryTypes T Y) = 2 ^ #Y :=
  le_antisymm (graphTheoryTypes_le T Y) (h ▸ graphTypes_le_graphTheoryTypes T G Y)

/-- A family indexed by all subsets of `Y` and separated by graph isomorphism
gives the maximum possible number of types, even if built on another carrier. -/
theorem graphTypes_max {X Y : Type} [Uncountable Y] {T : HubFormulas.lang.Theory}
    {G : SimpleGraph X} {V : Type} (hV : #V = #Y) (F : Set Y → SimpleGraph V)
    (sat : ∀ s, GraphClass T G (F s))
    (sep : ∀ s t, Nonempty (F s ≃g F t) → s = t) :
    #(GraphTypes T G Y) = 2 ^ #Y := by
  refine le_antisymm ((graphTypes_le_graphTheoryTypes T G Y).trans (graphTheoryTypes_le T Y)) ?_
  obtain ⟨e⟩ := Cardinal.eq.mp hV.symm
  let iso (s : Set Y) := SimpleGraph.Iso.comap e (F s)
  let typeOf (s : Set Y) : GraphTypes T G Y :=
    Quotient.mk _ ⟨(F s).comap e, (sat s).of_iso (iso s)⟩
  rw [← mk_set]
  apply mk_le_of_injective (f := typeOf)
  intro s t h
  obtain ⟨i⟩ : Nonempty ((F s).comap e ≃g (F t).comap e) := Quotient.exact h
  exact sep s t ⟨((iso s).symm.trans i).trans (iso t)⟩

end VCSimpler.FO.TriangleGraph
