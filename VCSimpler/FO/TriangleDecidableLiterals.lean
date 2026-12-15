module

public import VCSimpler.FO.TriangleDecidableLiteralsBounds
public import VCSimpler.FO.AuxiliaryDecidableBounds

/-! # Bounded recognition of the T2 exclusivity axioms -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language TauCeti
open scoped EffectiveSearch.Graph
open Auxiliary.EffectiveDiagram (Symbol)
open Auxiliary.EffectiveDiagram.Recognition (exists_le)
open Primrec (fst snd)

namespace LiteralBounds

private theorem alls (n x : ℕ) : x.unpair.2 ≤ (FormulaCode.all^[n] x).unpair.2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (all _).le

private theorem iff_left (x y : ℕ) : x.unpair.2 ≤ (FormulaCode.iff x y).unpair.2 := by
  rw [FormulaCode.iff_def, FormulaCode.inf_def]
  exact ((imp x y).1.trans (imp _ _).1).trans (neg _)

end LiteralBounds

/-- The positive literal survives inside the universally closed equivalence. -/
theorem exclusiveCode_bounds {r : Symbol} (hr : r ∈ symbols) :
    r.1 ≤ (exclusiveCode r).unpair.2 ∧ r.2 ≤ (exclusiveCode r).unpair.2 := by
  have h : (literal r.1 true (r, List.range r.1)).unpair.2 ≤ (exclusiveCode r).unpair.2 := by
    dsimp only [exclusiveCode]
    exact le_trans (LiteralBounds.iff_left _ _)
      ((LiteralBounds.imp _ _).2.trans (LiteralBounds.alls _ _))
  obtain ⟨h₁,h₂⟩ := literal_bounds_of_symbol r.1 true (List.range r.1) hr
  exact ⟨h₁.trans h,h₂.trans h⟩

/-- Search both symbol coordinates up to the token code and check that the
candidate symbol is valid and compiles back to the given sentence code. -/
theorem primrec_exclusiveTheory : PrimrecPred (EffectiveSearch.axiomCodes exclusiveTheory) := by
  have scan : PrimrecPred fun x : ℕ => ∃ i ≤ x.unpair.2, ∃ j ≤ x.unpair.2,
      (i,j) ∈ symbols ∧ exclusiveCode (i,j) = x := by
    apply exists_le (snd.comp Primrec.unpair)
    apply exists_le (snd.comp (Primrec.unpair.comp snd))
    have r : Primrec fun p : ℕ × ℕ × ℕ => (p.2.1,p.1) := (fst.comp snd).pair fst
    exact (primrec_symbols.comp r).and (Primrec.eq.comp (primrec_exclusiveCode.comp r)
      (snd.comp snd))
  apply scan.of_eq
  intro x
  constructor
  · rintro ⟨i,_,j,_,hr,rfl⟩
    obtain ⟨n,R,e⟩ := mem_symbols.mp hr
    obtain ⟨σ,c,_⟩ := exclusive_correct R
    rw [e] at c
    exact ⟨σ,⟨_,hr,c.symm⟩,c⟩
  · rintro ⟨σ,⟨r,hr,e⟩,h⟩
    rw [← h, ← e]
    exact ⟨_,(exclusiveCode_bounds hr).1,_,(exclusiveCode_bounds hr).2,hr,rfl⟩

end VCSimpler.FO.TriangleGraph.EffectiveTests
