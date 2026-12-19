module

public import VCSimpler.FO.FaceFamilyLabels

/-! # A lower bound for the grade of a trace from retained generators -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceFamily

open Finset VCSimpler.FO.Unsigned.System
open scoped Classical

/-- Each generator of the face retained in the trace contributes at least
one unit of grade, independently of the labels of the other points. -/
theorem grade_ge {J X : Type} [DecidableEq J] [DecidableEq X]
    {F : FaceFamily (J × ℕ) X} {gen : (J × ℕ) ↪ X} (p : F.Presented gen)
    {R : Set X} {s Q : Finset (J × ℕ)} (hs : 1 < s.card) (sub : Q ⊆ s)
    (keep : ∀ z ∈ Q, gen z ∈ R) :
    Q.card ≤ F.atlas.data.grade (trace R (univ.map (F.pos s))) := by
  obtain ⟨ι,dec,D,I,ideal,grade,seed⟩ := p s hs
  have atPoint (z : ↥Q) := seed z (sub z.property)
  choose pick hp zero x cell point using atPoint
  have inj : Function.Injective pick := by
    intro u v eq
    have e : x u = x v := singleton_inj.mp
      ((cell u).symm.trans ((congrArg D.cell eq).trans (cell v)))
    exact Subtype.ext (gen.injective
      ((point u).symm.trans ((congrArg (F.pos s) e).trans (point v))))
  let a : ↥Q ↪ ι := ⟨pick,inj⟩
  have size : (univ.map a).card = Q.card := by simp
  unfold trace
  rw [filter_map,F.atlas.grade_map (F.chart s),grade]
  refine size.ge.trans (SupportGrade.Diagram.generators_le_grade ideal ?_ ?_)
  · intro j hj
    obtain ⟨z,_,rfl⟩ := mem_map.mp hj
    exact hp z
  intro j hj
  obtain ⟨z,_,rfl⟩ := mem_map.mp hj
  rw [show D.cell (a z) = {x z} from cell z]
  have kept : F.pos s (x z) ∈ R := by rw [point]; exact keep z z.property
  exact ⟨zero z,card_singleton _,singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,kept⟩)⟩

end VCSimpler.FO.Unsigned.FaceFamily
