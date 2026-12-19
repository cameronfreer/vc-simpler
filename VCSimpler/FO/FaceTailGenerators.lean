module

public import VCSimpler.FO.FaceUnionGenerators

/-! # Generator rounds in assembled faces with a descending tail

Use the marks of the original patches in the assembled family. The
singleton faces force these marks to stamp the same generators as in
the ambient diagrams.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset System.LinearLabels
open scoped Classical

/-- If every occupied round of a patch occurs among its generators, the
same bound holds at every position of the corresponding assembled face. -/
theorem assembled_bounded {J : Type} [LinearOrder J]
    (F : Finset (J × ℕ) → Patch (Finset (J × ℕ) × ℕ) J)
    (good : ∀ s, Good Prod.fst s (F s))
    (sub : ∀ s t, s ⊆ t → Below s (F s) (F t))
    (bounded : ∀ s x i t, x ∈ (F s).pts → (F s).mark x = some (i,t) →
      ∃ z ∈ s, z.1 = i) :
    let A := assembled F Prod.fst good sub
    ∃ gen : (J × ℕ) ↪ AssembledPoint F, ∃ L : A.Labels J,
      A.Ambient gen ∧ L.Stamped gen ∧ (∀ s x, L.mark s x ≠ none) ∧
      ∀ s a i t, L.mark s a = some (i,t) → ∃ z ∈ s, z.1 = i := by
  obtain ⟨gen,_,amb,stamp,_⟩ := assembled_generators F good sub
  let A := assembled F Prod.fst good sub
  have mem (s) (a : Fin (F s).n) : (F s).f a ∈ (F s).pts := by
    rw [Patch.pts,← (F s).points]
    exact mem_map_of_mem _ (mem_univ _)
  let L : A.Labels J :=
    { mark := fun s => (F s).mark ∘ (F s).f
      valid := fun s => (F s).enum_labelled
      compatible := by
        intro s t st x y eq
        have e : (F s).f x = (F t).f y := congrArg Subtype.val eq
        exact ((sub s t st).mark _ (mem s x)).trans (congrArg (F t).mark e) }
  refine ⟨gen,L,amb,?_,fun s a => (good s).dep _ (mem s a),
    fun s a i t => bounded s _ i t (mem s a)⟩
  intro z
  obtain ⟨a,hit,_⟩ := stamp z
  have one : (F {z}).pts.card = 1 := by
    rw [Patch.pts,← (F {z}).points,card_map,card_univ,Fintype.card_fin,
      (good {z}).size,card_singleton,faceSize]
  have hz := mem_singleton_self z
  have eq := card_le_one_iff.mp one.le (mem {z} a) ((good {z}).seed_mem hz)
  exact ⟨a,hit,(congrArg (F {z}).mark eq).trans ((good {z}).seeds z hz).1⟩

open Cardinal OrderMarkers

/-- The reverse natural tail and countably many copies per round leave
the cardinality of an infinite ordinal unchanged. -/
theorem augmented_card {α : Ordinal.{0}} (large : ℵ₀ ≤ α.card) :
    Cardinal.mk (OrderMarkers.Augment α.ToType × ℕ) = α.card := by
  change Cardinal.mk ((α.ToType ⊕ ℕ) × ℕ) = α.card
  rw [mk_prod,lift_id,lift_id,mk_sum,lift_id,lift_id,mk_toType,mk_nat,
    Cardinal.add_eq_left large large,Cardinal.mul_eq_left large large aleph0_ne_zero]

/-- The appended reverse natural order contributes no well-founded rounds. -/
theorem w_augmented (α : Ordinal.{0}) : w (OrderMarkers.Augment α.ToType) = α := by
  let _ : WellFoundedLT (wfPart α.ToType) := wellFounded_wfPart _
  let _ : WellFoundedLT (wfPart (Augment α.ToType)) := wellFounded_wfPart _
  exact (wfPartIso α.ToType).ordinalType_congr.symm.trans (w_toType α)

end VCSimpler.FO.Unsigned.FaceBoundary
