module

public import VCSimpler.FO.AuxiliaryEffectiveMaps

/-! # Effective verification of the S4 weight inequality -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveMaps

open EffectiveDiagram EffectiveLegal Primrec Encodable

variable {M : Type} {m n k h : ℕ} {e : M ↪ Fin m} {d : List ℕ} {T : EffectiveDiagram.Table}
  {α : Type} [Primcodable α]

def value (T : DB) (d : Vec) (i : ℕ) (l : Vec) (u : ℕ) :=
  threshold T 0 u ∨ ∃ x ∈ d, x ∈ l ∧ ∃ y ∈ d, y ∈ l ∧ weight T i x y u

def maximum (T : DB) (d : Vec) (i : ℕ) (l : Vec) (u : ℕ) :=
  value T d i l u ∧ ∀ v ∈ d, value T d i l v → ¬ below T u v

theorem value_iff (sp : Spans e d) (ht : T ∈ tables h m) (i : ℕ) (a b : Fin k → M) (u : M) :
    value T d i (vec e a ++ vec e b) (number e u) ↔
      u ∈ @weightValues M (read (number e) h T).model i (Set.range a ∪ Set.range b) := by
  simp only [value,some_span sp,read_threshold ht,List.mem_append,vec_mem,read_weight ht]
  rfl

theorem maximum_iff (sp : Spans e d) (ht : T ∈ tables h m) (i : ℕ) (a b : Fin k → M) (u : M) :
    maximum T d i (vec e a ++ vec e b) (number e u) ↔
      @SetWeight M (read (number e) h T).model i (Set.range a ∪ Set.range b) u := by
  simp only [maximum,all_span sp,value_iff sp ht,read_below ht]
  rfl

def weightMaps (i : ℕ) (d : Vec) (T : DB) :=
  ∀ z ∈ d, ∀ a ∈ vectors d (width (i+1)), ∀ b ∈ vectors d (width (i+1)),
    ∀ y ∈ vectors d (width (i+2)), ∀ r ∈ vectors d (width (i+2)),
    defined T i z a y → defined T i z b r → ∀ u ∈ d, ∀ v ∈ d,
      maximum T d i (a ++ b) u → maximum T d (i+1) (y ++ r) v → ¬ below T u v

theorem weightMaps_iff (sp : Spans e d) (ht : T ∈ tables h m) (i : ℕ) :
    weightMaps i d T ↔ @MapWeightLaws (i+1) inferInstance M (read (number e) h T).model := by
  simp only [weightMaps,all_span sp,everyVec sp,defined_iff ht,maximum_iff sp ht,read_below ht]
  rfl

set_option maxHeartbeats 1800000 in
theorem primrec_weightMaps : PrimrecPred fun p : Sample => weightMaps p.1 p.2.1 p.2.2 := by
  unfold weightMaps maximum value
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply someSlot
    | apply PrimrecPred.and
    | apply PrimrecPred.or
    | apply PrimrecPred.not
    | apply implies
    | apply prMem
    | apply prAppend
    | apply pr_below
    | apply pr_weight
    | apply pr_threshold
    | apply prDefined
    | apply prVec
    | apply prWidth
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right
    | exact Primrec.const _

end VCSimpler.FO.Auxiliary.EffectiveMaps
