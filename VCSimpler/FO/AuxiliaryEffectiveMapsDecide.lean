module

public import VCSimpler.FO.AuxiliaryEffectiveMapsScheme
public import VCSimpler.FO.AuxiliaryEffectiveAxiomsBase

/-! # Executable checks on proposed S5 inputs -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveMaps

open EffectiveDiagram EffectiveLegal Primrec Encodable

variable {M : Type} {m n k h : ℕ} {e : M ↪ Fin m} {d : List ℕ} {T : EffectiveDiagram.Table}
  {α : Type} [Primcodable α]

open EffectiveSearch

section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

@[instance_reducible] def decideBasic : DecidablePred basic := by
  intro p
  unfold basic separated ordered tree weights uniqueSlot node vertex below ord threshold parent sim weight
  infer_instance

@[instance_reducible] def decideShape : DecidablePred shape := by
  rintro ⟨h,n,o,r,T⟩
  simp only [shape]
  unfold ord node vertex
  infer_instance

local instance (i : ℕ) (l : Vec) (T : DB) : Decidable (basicMaps i l T) := by
  unfold basicMaps listed constant edge bij move node threshold vertex row
  infer_instance

local instance (i : ℕ) (l : Vec) (T : DB) : Decidable (weightMaps i l T) := by
  unfold weightMaps defined maximum value constant move threshold weight below
  infer_instance

local instance (i : ℕ) (l : Vec) (T : DB) : Decidable (blockMaps i l T) := by
  unfold blockMaps defined transport same inside edge constant move row threshold weight
  infer_instance

@[instance_reducible] def decideS4 : DecidablePred checkS4 := by
  intro p
  unfold checkS4 levels
  infer_instance

end

/-- Test sublist membership directly, avoiding the powerset of all atoms. -/
theorem candidate_iff (o r : Vec) (T : DB) :
    (h,n,o,r,T) ∈ candidates h n ↔ o.Sublist (List.range n) ∧
      r.Sublist (List.range n) ∧ T.Sublist (atoms h (n+1)) := by
  constructor
  · intro hp
    obtain ⟨o',ho,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨r',hr,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨List.mem_sublists'.mp ho,List.mem_sublists'.mp hr,List.mem_sublists'.mp ht⟩
  · rintro ⟨ho,hr,ht⟩
    exact List.mem_flatMap.mpr ⟨o,List.mem_sublists'.mpr ho,List.mem_flatMap.mpr
      ⟨r,List.mem_sublists'.mpr hr,List.mem_map.mpr ⟨T,List.mem_sublists'.mpr ht,rfl⟩⟩⟩

section
variable [DecidablePred checkS3]

local instance (p : Sample) : Decidable (finiteCheck p) := by
  letI := decideBasic
  letI := decideS4
  unfold finiteCheck
  infer_instance

@[instance_reducible] def decideLegal : DecidablePred (· ∈ legalInputs MapBlockLaws) := by
  rintro ⟨h,n,o,r,T⟩
  letI := decideShape
  letI : Decidable ((h,n,o,r,T) ∈ candidates h n) := decidable_of_iff _ (candidate_iff o r T).symm
  apply decidable_of_iff _ (legalInputs_iff (h,n,o,r,T)).symm

end

end VCSimpler.FO.Auxiliary.EffectiveMaps
