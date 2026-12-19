module

public import VCSimpler.FO.FaceUnionPatch
public import VCSimpler.FO.FaceUnionCompleted
public import VCSimpler.FO.FaceUnionReady

/-! # Storing a completed layout in its original coordinates

The simultaneous block agrees with the provisional data on every proper
part. This lets us reuse the sources of the roots and proper parts when
we replace the data of the diagram.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Completion FaceCompletion
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {P : Stage J}
  {f : Fin P.n ↪ X} {T : Diagram ℕ X} {I : Finset ℕ} (b : Layout P f T I)

private def storedDiagram : Diagram ℕ X := { T with data := place b.block f }

private abbrev storedStage (adm : Admissible b.block) : Stage J :=
  ⟨P.n,b.block,P.l,b.laws,b.labelled,fun _ _ _ i => adm.of_embedding i⟩

/-- Storing the simultaneous block preserves all data on each old proper part. -/
theorem stored_same {C : Finset X} (p : T.data.part C) (small : C.card < P.n) :
    Union.SameOn T.data (place b.block f) C := by
  rw [b.data] at p
  obtain ⟨E,part,rfl⟩ := p
  rw [card_map] at small
  have h := b.preserves.on_part E part small
  rw [b.data]
  constructor
  · intro A a
    obtain ⟨V,v,rfl⟩ := subset_map_iff.mp a
    rw [place_part,place_part]
    exact h.part V v
  · intro A a
    obtain ⟨V,v,rfl⟩ := subset_map_iff.mp a
    rw [place_grade,place_grade]
    exact h.grade V v
  · intro A a x hx
    obtain ⟨V,v,rfl⟩ := subset_map_iff.mp a
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    rw [place_row,place_row]
    exact h.row V v y hy

private theorem stored_agree :
    Agree T (storedDiagram b) (records P f) (records P f) I := by
  refine ⟨b.ideal,fun _ _ => rfl,fun _ _ => rfl,?_,
    fun z _ => ⟨z,rfl,rfl⟩,fun z _ => ⟨z,rfl,rfl⟩⟩
  intro i hi
  obtain ⟨p,small⟩ := b.pieces i hi
  exact ⟨b.ready.closed,place_closed _ _ b.laws,p,stored_same b p small⟩

private theorem stored_layout (adm : Admissible b.block) :
    Layout (storedStage b adm) f (storedDiagram b) I := by
  have ag := stored_agree b
  refine ⟨rfl,b.ideal,b.cover,b.unused,?_,?_,?_⟩
  · intro i hi
    exact ⟨(ag.common i hi).symm.cell,(b.pieces i hi).2⟩
  · intro i hi
    obtain ⟨p,src⟩ := b.roots i hi
    have small := (card_le_card (T.root_sub_cell i)).trans_lt (b.pieces i hi).2
    have same := stored_same b p small
    exact ⟨(same.part _ (Subset.refl _)).mp p,src.transfer ag (b.ideal hi) same⟩
  · intro E a small
    change b.block.part E at a
    rw [b.preserves.parts] at a
    have p : T.data.part (E.map f) := by rw [b.data,place_part]; exact a
    have same := stored_same b p (by rw [card_map]; exact small)
    exact (b.proper E a small).transfer ag (Subset.refl _) same

private theorem stored_preserves :
    FaceTransport.Preserves T (storedDiagram b) (records P f) (records P f) I
      (Function.Embedding.refl ℕ) (Function.Embedding.refl X) := by
  have ag := stored_agree b
  have co : Coincide (records P f) (records P f) (T.carrier I) := fun _ => ⟨rfl,rfl⟩
  refine ⟨⟨b.ideal,fun _ _ => map_refl,fun _ _ => map_refl,?_⟩,?_,?_,co.rounds⟩
  · intro i hi B sub
    rw [map_refl]
    exact (ag.common i hi).same.grade B sub
  · intro i hi B sub
    rw [map_refl]
    exact (ag.common i hi).same.part B sub
  · intro i hi B sub x hx
    rw [map_refl]
    exact (ag.common i hi).same.row B sub x hx

private theorem stored_enumerate : enumerate (storedDiagram b).data f = b.block := by
  have e := enum_place b.block f (Function.Embedding.refl _)
  have a : (Function.Embedding.refl _).trans f = f := by ext; rfl
  rw [a] at e
  have pull : b.block = enumerate b.block (Function.Embedding.refl _) :=
    (Embedding.refl _ b.laws.whole).eq_pullback
  exact e.trans pull.symm

variable (adm : Admissible b.block) (code : ℕ → X) (inj : Set.InjOn code ↑I)
  (mark : X → Mark J) (labelsEq : mark ∘ f = P.l)

/-- Store the simultaneous block in the original diagram with the supplied
piece codes and point labels. Only the data field of the diagram changes. -/
def storePatch : Patch X J where
  T := { T with data := place b.block f }
  I := I
  n := P.n
  f := f
  mark := mark
  code := code
  inj := inj
  points := b.cover
  ready := by exact (stored_layout b adm).ready
  legal := by
    rw [labelsEq]
    exact (stored_layout b adm).onCells
  done := by
    rw [labelsEq]
    have layout := stored_layout b adm
    have done := completed_of_layout b adm (Function.Embedding.refl ℕ) (stored_preserves b)
      layout.ready layout.onCells (stored_enumerate b)
    rw [map_refl] at done
    exact done

/-- The original point enumeration reads back the simultaneous block. -/
theorem storePatch_enumerate :
    enumerate (storePatch b adm code inj mark labelsEq).T.data f = b.block :=
  stored_enumerate b

end
end VCSimpler.FO.Unsigned.FaceBoundary
