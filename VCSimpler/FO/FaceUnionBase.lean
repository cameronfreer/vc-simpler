module

public import VCSimpler.FO.FaceUnionPatch
public import VCSimpler.FO.FaceUnionSingleton

/-! # The empty patch and the one-generator patch

For the empty patch every cell and predecessor set is empty. A code is
needed only because the code function is total. In the seed patch the
generator itself codes the unique occupied cell.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow
open scoped Classical
noncomputable section

section Empty

variable (X J : Type) [DecidableEq X] [LinearOrder J] [Nonempty X]

def emptyPatch : Patch X J := by
  let T : Diagram ℕ X :=
    { pred := fun _ => ∅
      irrefl := notMem_empty
      trans := fun _ => empty_subset _
      cell := fun _ => ∅
      overlap := by simp
      data := singletonData X }
  let f : Fin 0 ↪ X := ⟨Fin.elim0,fun a => Fin.elim0 a⟩
  let mark : X → Mark J := fun _ => none
  let L := labels (mark ∘ f) f
  have ran : univ.map f = ∅ := by simp
  have adm : Admissible (enumerate T.data f) := (admissible_empty_iff _).mpr trivial
  have retained : T.Retained ∅ := by
    refine ⟨T.ideal_empty,trivial,?_⟩
    intro E _ sub
    rw [T.carrier_empty] at sub
    refine .inr ⟨∅,T.ideal_empty,Subset.refl _,T.carrier_empty.trans (subset_empty.mp sub).symm,?_⟩
    intro A _ ae
    exact .inr ⟨∅,T.ideal_empty,Subset.refl _,
      T.carrier_empty.trans (subset_empty.mp (ae.trans sub)).symm⟩
  have ready : T.Ready := by
    refine ⟨fun _ _ _ _ => trivial,fun _ => ⟨0,f,ran,adm.laws⟩,fun _ => trivial,?_⟩
    intro j
    have root : T.root j = ∅ := empty_inter _
    exact .inr ⟨∅,retained,empty_subset _,T.carrier_empty.trans root.symm,T.matches_empty⟩
  have legal : L.OnCells T := by
    intro z j
    have cell : T.cell j = ∅ := rfl
    have cut : restrictTo ∅ (L.cut z) = stay ∅ := funext fun _ => inter_empty _
    rw [cell,inter_empty,cut]
    exact stay_legal _ _
  have roots : Roots T L ∅ := fun _ h => (notMem_empty _ h).elim
  have points := ran.trans T.carrier_empty.symm
  have done : Completed T L ∅ := by
    refine ⟨retained,T.matches_empty,?_,⟨0,f,points,adm⟩,?_,roots,fun j _ z => legal z j⟩
    · intro B b
      have good := valid_plan ready legal T.ideal_empty roots B b
      rw [T.carrier_empty] at b
      funext t
      exact Subset.antisymm ((good.sub t).trans (b.trans (empty_subset _)))
        ((filter_subset _ _).trans (b.trans (empty_subset _)))
    · intro C _ lt
      exact (lt.2 (by rw [T.carrier_empty]; exact empty_subset _)).elim
  exact
    { T := T
      I := ∅
      n := 0
      f := f
      mark := mark
      code := fun _ => Classical.choice (inferInstance : Nonempty X)
      inj := fun _ h => (notMem_empty _ h).elim
      points := points
      ready := ready
      legal := legal
      done := done }

@[simp] theorem pts_empty : (emptyPatch X J).pts = ∅ :=
  (emptyPatch X J).T.carrier_empty

@[simp] theorem tags_empty : (emptyPatch X J).tags = ∅ :=
  image_empty _

end Empty

variable {X J : Type} [DecidableEq X] [LinearOrder J]

def seedPatch (x : X) (i : J) : Patch X J where
  T := singletonDiagram x
  I := {0}
  n := 1
  f := singletonPos x
  mark := fun _ => some (i,1)
  code := fun _ => x
  inj := by
    intro a ha b hb _
    exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
  points := singleton_cover x
  ready := singleton_ready x
  legal := (singleton_seed x i).2.1
  done := (singleton_seed x i).2.2

@[simp] theorem pts_seed (x : X) (i : J) : (seedPatch x i).pts = {x} :=
  singleton_carrier x

@[simp] theorem tags_seed (x : X) (i : J) : (seedPatch x i).tags = {x} :=
  image_singleton _ _

end
end VCSimpler.FO.Unsigned.FaceBoundary
