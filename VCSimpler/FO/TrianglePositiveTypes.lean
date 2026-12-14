module

public import VCSimpler.FO.TrianglePositiveDiagram
public import Mathlib.ModelTheory.Topology.Types
-- Mathlib keeps the compactness instance for the space of types private.
import all Mathlib.ModelTheory.Topology.Types

/-! # Compactness of positive types

First separate a single type from the compact set on which a formula
fails. A second finite subcover gives one positive formula on the
whole type space. Both steps retain existential prenex syntax.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Positive

open FirstOrder FirstOrder.Language HubFormulas

variable {α : Type} {T : lang.Theory}

def locus (T : lang.Theory) (φ : lang.Formula α) : Set (T.CompleteType α) :=
  T.typesWith (Formula.equivSentence φ)

theorem mem_locus {M : Type} [lang.Structure M] [Nonempty M] [M ⊨ T]
    {v : α → M} {φ : lang.Formula α} : T.typeOf v ∈ locus T φ ↔ φ.Realize v :=
  Theory.CompleteType.formula_mem_typeOf (T := T) (v := v) (φ := φ)

theorem mem_locus_not {p : T.CompleteType α} {φ : lang.Formula α} :
    p ∈ locus T φ.not ↔ p ∉ locus T φ := by
  obtain ⟨M,v,rfl⟩ := T.exists_modelType_is_realized_in p
  rw [mem_locus,mem_locus,Formula.realize_not]

/-- Inclusion on the positive formulas already gives equality on the
entire space of complete types. -/
theorem ElementaryHoms.type_eq (core : ElementaryHoms T) {p q : T.CompleteType α}
    (inc : ∀ ψ : lang.Formula α, IsExistentialPositive ψ →
      p ∈ locus T ψ → q ∈ locus T ψ) : p = q := by
  obtain ⟨M,a,rfl⟩ := T.exists_modelType_is_realized_in p
  obtain ⟨N,b,rfl⟩ := T.exists_modelType_is_realized_in q
  have h : Included a b :=
    fun ψ pos ha => mem_locus.mp (inc ψ pos (mem_locus.mpr ha))
  apply SetLike.ext
  intro σ
  rw [Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
  exact h.agree core M.is_model N.is_model _

private theorem finite_cover {ι : Type} (φ : lang.Formula α) (θ : ι → lang.Formula α)
    (cover : ∀ p ∈ locus T φ, ∃ i, p ∈ locus T (θ i)) :
    ∃ s : Finset ι, ∀ p ∈ locus T φ, ∃ i : s, p ∈ locus T (θ i.val) := by
  have closed : IsClosed (locus T φ) := _root_.CompleteType.isClosed_typesWith _
  have op (i : ι) : IsOpen (locus T (θ i)) := _root_.CompleteType.isOpen_typesWith _
  obtain ⟨s,sub⟩ := closed.isCompact.elim_finite_subcover _ op
    (fun p hp => Set.mem_iUnion.mpr (cover p hp))
  refine ⟨s,fun p hp => ?_⟩
  obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp (sub hp)
  exact ⟨⟨i,hi⟩,hit⟩

/-- A finite conjunction of members of the positive type of p forces
the given formula. -/
theorem ElementaryHoms.neighborhood (core : ElementaryHoms T) (φ : lang.Formula α)
    (p : T.CompleteType α) (hp : p ∈ locus T φ) :
    ∃ ψ : lang.Formula α, IsExistentialPositive ψ ∧
      p ∈ locus T ψ ∧ locus T ψ ⊆ locus T φ := by
  let I := {ψ : lang.Formula α // IsExistentialPositive ψ ∧ p ∈ locus T ψ}
  have cover (q : T.CompleteType α) (hq : q ∈ locus T φ.not) :
      ∃ i : I, q ∈ locus T i.val.not := by
    by_contra miss
    have same : p = q := core.type_eq fun ψ pos hψ => by
      by_contra absent
      exact miss ⟨⟨ψ,pos,hψ⟩,mem_locus_not.mpr absent⟩
    exact mem_locus_not.mp hq (same ▸ hp)
  obtain ⟨s,hs⟩ := finite_cover φ.not (fun i : I => i.val.not) cover
  obtain ⟨ψ,pos,real⟩ := IsExistentialPositive.conjunction
    (θ := fun i : s => i.val.val) (fun i => i.val.property.1)
  have all (q : T.CompleteType α) : q ∈ locus T ψ ↔ ∀ i : s, q ∈ locus T i.val.val := by
    obtain ⟨M,v,rfl⟩ := T.exists_modelType_is_realized_in q
    simp only [mem_locus,real M v]
  refine ⟨ψ,pos,(all p).mpr (fun i => i.val.property.2),?_⟩
  intro q hq
  by_contra no
  obtain ⟨i,hi⟩ := hs q (mem_locus_not.mpr no)
  exact mem_locus_not.mp hi ((all q).mp hq i)

/-- Elimination to existential positive formulas for an adjacency
theory whose edge-preserving maps are elementary. -/
theorem ElementaryHoms.eliminate (core : ElementaryHoms T) (φ : lang.Formula α) :
    ∃ ψ : lang.Formula α, IsExistentialPositive ψ ∧ (φ ⇔[T] ψ) := by
  let I := {ψ : lang.Formula α // IsExistentialPositive ψ ∧ locus T ψ ⊆ locus T φ}
  have cover (p : T.CompleteType α) (hp : p ∈ locus T φ) :
      ∃ i : I, p ∈ locus T i.val := by
    obtain ⟨ψ,pos,hp',sub⟩ := core.neighborhood φ p hp
    exact ⟨⟨ψ,pos,sub⟩,hp'⟩
  obtain ⟨s,hs⟩ := finite_cover φ (fun i : I => i.val) cover
  obtain ⟨ψ,pos,real⟩ := IsExistentialPositive.disjunction
    (θ := fun i : s => i.val.val) (fun i => i.val.property.1)
  refine ⟨ψ,pos,Theory.models_formula_iff.mpr ?_⟩
  intro M v
  rw [Formula.realize_iff,real M v]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := hs (T.typeOf v) (mem_locus.mpr h)
    exact ⟨i,mem_locus.mp hi⟩
  · rintro ⟨i,hi⟩
    exact mem_locus.mp (i.val.property.2 (mem_locus.mpr hi))

end VCSimpler.FO.TriangleGraph.Positive
