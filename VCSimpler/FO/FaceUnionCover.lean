module

public import VCSimpler.FO.FaceUnionPasting
public import VCSimpler.FO.FaceUnionCompleted
public import VCSimpler.FO.FaceUnionReady

/-! # A union of compatible proper faces is a boundary for completion -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n m : ℕ}

namespace Pasting
variable {ι : Type} {S : Finset ι} {F : ι → Patch X J} (a : Pasting S F)

abbrev history := labels (a.mark ∘ a.f) a.f

theorem carrier : a.T.carrier a.I = S.biUnion (fun i => (F i).pts) := by
  rw [a.used]
  ext x
  constructor
  · intro h
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,ui⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨i,hi,by rw [(a.inside i hi).carrier]; exact a.T.cell_sub ui hx⟩
  · intro h
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp h
    rw [(a.inside i hi).carrier] at xi
    exact a.T.carrier_mono (subset_biUnion_of_mem (fun j => (F j).I.map (a.e j)) hi) xi

theorem index {j} (hj : j ∈ a.I) : ∃ i ∈ S, j ∈ (F i).I.map (a.e i) := by
  rw [a.used] at hj
  exact mem_biUnion.mp hj

theorem ready (ne : S.Nonempty) : a.T.Ready := by
  obtain ⟨i,hi⟩ := ne
  have empty : a.T.data.part ∅ := ((a.inside i hi).same.part _ (empty_subset _)).mp (F i).empty
  have pres : Union.Presented a.T.data ∅ := by
    let e : Fin 0 ↪ X := ⟨Fin.elim0,fun u => Fin.elim0 u⟩
    refine ⟨0,e,by simp,((admissible_empty_iff _).mpr ?_).laws⟩
    change a.T.data.part ((∅ : Finset (Fin 0)).map e)
    rwa [map_empty]
  apply ready_of_local_sources a.closed empty pres
  intro j
  by_cases h : j ∈ a.I
  · obtain ⟨u,hu,q⟩ := a.index h
    exact .inr ⟨_,_,_,(F u).ready,(a.inside u hu).maps,q,(a.inside u hu).same⟩
  exact .inl (a.unused _ h)

theorem legal : a.history.OnCells a.T := by
  intro z j
  by_cases h : j ∈ a.I
  · obtain ⟨i,hi,mem⟩ := a.index h
    obtain ⟨u,hu,rfl⟩ := mem_map.mp mem
    exact (a.inside i hi).legal a.closed hu z
  rw [(a.unused j h).1,inter_empty]
  have eq : restrictTo ∅ (a.history.cut z) = stay ∅ := funext fun _ => inter_empty _
  rw [eq]; exact stay_legal _ _

theorem complete (ne : S.Nonempty) {i} (hi : i ∈ S) :
    Completed a.T a.history ((F i).I.map (a.e i)) :=
  (F i).done.transport (F i).ready (F i).legal (a.inside i hi).preserves
    (a.ready ne) a.legal (a.inside i hi).same

theorem cover (ne : S.Nonempty) (strict : ∀ i ∈ S, (F i).pts ⊂ S.biUnion (fun i => (F i).pts)) :
    Cover a.T a.I a.f (a.mark ∘ a.f) := by
  have face (i) (hi : i ∈ S) :
      (F i).I.map (a.e i) ⊆ a.I ∧
      a.T.carrier ((F i).I.map (a.e i)) ⊂ a.T.carrier a.I ∧
      Completed a.T a.history ((F i).I.map (a.e i)) := by
    refine ⟨?_,?_,a.complete ne hi⟩
    · rw [a.used]; exact subset_biUnion_of_mem (fun j => (F j).I.map (a.e j)) hi
    · rw [← (a.inside i hi).carrier,a.carrier]; exact strict i hi
  refine ⟨a.ready ne,a.ideal,a.points.trans a.carrier.symm,
    (a.parts _).mpr (.inl a.carrier),a.unused,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,h⟩ := a.index hj
    obtain ⟨sub,lt,done⟩ := face _ hi
    exact ⟨_,sub,lt,done,h⟩
  intro C h sm
  rcases (a.parts C).mp h with eq | ⟨i,hi,sub,_⟩
  · exact (sm.2 (a.carrier.trans eq.symm).le).elim
  obtain ⟨inc,lt,done⟩ := face _ hi
  exact ⟨_,inc,lt,done,by rwa [← (a.inside i hi).carrier]⟩

end Pasting
end
end VCSimpler.FO.Unsigned.FaceBoundary
