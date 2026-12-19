module

public import VCSimpler.FO.FaceUnionFamily
public import VCSimpler.FO.FaceFamilyLabels

/-! # Generators and departure labels of the assembled family

The stored grades and rows agree with the simultaneous calculation on
each completed patch. Its point enumeration therefore reads the labels
of that calculation, and the generator positions agree on all faces.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical

variable {X J : Type} [DecidableEq X] [LinearOrder J]

/-- The labels on the cells of a completed patch give legal rounds in
the patch's own enumeration, including on masks meeting several cells. -/
theorem Patch.enum_labelled (p : Patch X J) :
    Labelled (enumerate p.T.data p.f) (p.mark ∘ p.f) := by
  let D := face p.ready p.legal p.done.retained p.done.roots p.f p.points
  have grades : (enumerate p.T.data p.f).grade = D.grade :=
    funext fun B => (p.done.grades (mapped p.points B)).symm
  have cuts : (enumerate p.T.data p.f).cuts = D.cuts := by
    funext B t
    apply map_injective p.f
    have eq := face_cuts p.ready p.legal p.done.retained p.done.roots p.points B t
    rw [p.done.cuts _ (mapped p.points B)] at eq
    refine Eq.trans ?_ eq.symm
    rw [Data.cuts,Data.cuts,filter_map]
    rfl
  apply of_whole p.enum_admissible.laws
  intro i
  rw [grades,cuts]
  change Legal D.part D.grade D.cuts _ _
  unfold D
  apply face_legal
  have w := (valid_plan p.ready p.legal p.ideal p.done.roots).records
    p.ready.coherent p.ideal p.legal i
  let l := p.mark ∘ p.f
  rw [restrict_self (r := (labels l p.f).cut i) (fun t => mapped p.points (seq l i t)),
    inter_eq_left.mpr (show (labels l p.f).mask i ⊆ p.T.carrier p.I from
      mapped p.points (mask l i))] at w
  exact w

/-- Use the original seed coordinates as generators. The ambient
diagrams witness the grade formula in every enumerated block. -/
theorem assembled_generators
    (F : Finset (J × ℕ) → Patch (Finset (J × ℕ) × ℕ) J)
    (good : ∀ s, Good Prod.fst s (F s))
    (sub : ∀ s t, s ⊆ t → Below s (F s) (F t)) :
    let A := assembled F Prod.fst good sub
    ∃ gen : (J × ℕ) ↪ AssembledPoint F, ∃ L : A.Labels J,
      A.Ambient gen ∧ L.Stamped gen ∧ ∀ s x, L.mark s x ≠ none := by
  let A := assembled F Prod.fst good sub
  have mem (s) (x : Fin (F s).n) : (F s).f x ∈ (F s).pts := by
    rw [Patch.pts,← (F s).points]
    exact mem_map_of_mem _ (mem_univ _)
  have hit (s) (z) (hz : z ∈ s) : seed z ∈ univ.map (F s).f := by
    rw [(F s).points]
    exact (good s).seed_mem hz
  let gen : (J × ℕ) ↪ AssembledPoint F :=
    { toFun := fun z => ⟨seed z,hit {z} z (mem_singleton_self _)⟩
      inj' := by
        intro z w h
        have e : ({z} : Finset (J × ℕ)) = {w} :=
          congrArg (fun a : AssembledPoint F => a.val.1) h
        simpa using e }
  let L : A.Labels J :=
    { mark := fun s => (F s).mark ∘ (F s).f
      valid := fun s => (F s).enum_labelled
      compatible := by
        intro s t st x y eq
        have e : (F s).f x = (F t).f y := congrArg Subtype.val eq
        exact ((sub s t st).mark _ (mem s x)).trans (congrArg (F t).mark e) }
  refine ⟨gen,L,?_,?_,?_⟩
  · intro s _
    refine ⟨Finset (J × ℕ) × ℕ,ℕ,inferInstance,inferInstance,(F s).T,(F s).I,(F s).f,
      (F s).ideal,(F s).points,fun B => ((F s).done.grades (mapped (F s).points B)).symm,?_⟩
    intro z hz
    obtain ⟨j,hj,pred,cell⟩ := ((good s).seeds z hz).2
    obtain ⟨x,_,e⟩ := mem_map.mp (hit s z hz)
    exact ⟨j,hj,pred,x,cell.trans (congrArg (fun b => ({b} : Finset _)) e.symm),Subtype.ext e⟩
  · intro z
    have hz := mem_singleton_self z
    obtain ⟨x,_,e⟩ := mem_map.mp (hit {z} z hz)
    exact ⟨x,Subtype.ext e,(congrArg (F {z}).mark e).trans ((good {z}).seeds z hz).1⟩
  · exact fun s x => (good s).dep _ (mem s x)

end VCSimpler.FO.Unsigned.FaceBoundary
