module

public import VCSimpler.FO.AuxiliaryEffectiveMapsFamily

/-! # Checking transport of closed blocks and their complete rows -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveMaps

open EffectiveDiagram EffectiveLegal Primrec Encodable

variable {M : Type} {m n k h : ℕ} {e : M ↪ Fin m} {d : List ℕ} {T : EffectiveDiagram.Table}
  {α : Type} [Primcodable α]

open EffectiveBlock (words)

def transport (i : ℕ) (d : Vec) (T : DB) (z t : ℕ) (a y : Rows) :=
  (∀ v ∈ vectors d (width (i+1)), inside v a.flatten → edge T i v t →
    ∃ w ∈ vectors d (width (i+2)), inside w y.flatten ∧ move T i z v w) ∧
  (∀ w ∈ vectors d (width (i+2)), inside w y.flatten → edge T (i+1) w t →
    ∃ v ∈ vectors d (width (i+1)), inside v a.flatten ∧ move T i z v w) ∧
  (∀ j ∈ List.range (i+1), same (item y 0) (item y j) → same (item a 0) (item a j))

theorem transport_iff (sp : Spans e d) (ht : T ∈ tables h m) (i : ℕ) (z t : M)
    (a : Family (i+1) (width (i+1)) M) (y : Family (i+1) (width (i+2)) M) :
    transport i d T (number e z) (number e t) (mat e a) (mat e y) ↔
      @BlockTransport M (read (number e) h T).model (i+1) inferInstance z t a y := by
  simp only [transport,allPick sp,somePick sp,edge_iff ht,move_iff ht,all_fin,item_mat,
    item_zero,same_iff,BlockTransport]

abbrev TransportInput := ℕ × Vec × DB × ℕ × ℕ × Rows × Rows

set_option maxHeartbeats 900000 in
theorem primrec_transport : PrimrecPred fun p : TransportInput =>
    transport p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
  unfold transport
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply someSlot
    | apply PrimrecPred.and
    | apply implies
    | apply prInside
    | apply prSame
    | apply prItem
    | apply prFlat
    | apply prEdge
    | apply prMove
    | apply prVec
    | apply prWidth
    | apply prRange
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right
    | exact Primrec.const _

theorem prTransport {i z t : α → ℕ} {d : α → Vec} {T : α → DB} {a y : α → Rows}
    (hi : Primrec i) (hd : Primrec d) (hT : Primrec T) (hz : Primrec z)
    (ht : Primrec t) (ha : Primrec a) (hy : Primrec y) :
    PrimrecPred fun p => transport (i p) (d p) (T p) (z p) (t p) (a p) (y p) :=
  primrec_transport.comp
    (hi.pair (hd.pair (hT.pair (hz.pair (ht.pair (ha.pair hy))))))

def blockMaps (i : ℕ) (d : Vec) (T : DB) :=
  ∀ z ∈ d, ∀ t ∈ d, ∀ s ∈ d,
    ∀ a ∈ words (vectors d (width (i+1))) (i+1),
    ∀ y ∈ words (vectors d (width (i+2))) (i+1),
      threshold T 0 s → threshold T 1 t →
      (∀ j ∈ List.range (i+1), defined T i z (item a j) (item y j)) →
      (∀ x ∈ a.flatten, ∀ w ∈ a.flatten, x ≠ w → weight T i x w s) →
      transport i d T z t a y ∧ ∀ u ∈ d, ∀ v ∈ d,
        (row T i a.flatten u v ↔ row T (i+1) (duplicate y).flatten u v)

theorem blockMaps_iff (sp : Spans e d) (ht : T ∈ tables h m) (i : ℕ) :
    blockMaps i d T ↔ @MapBlockLaws (i+1) inferInstance M (read (number e) h T).model := by
  simp only [blockMaps,all_span sp,everyMat sp,read_threshold ht,all_fin,item_mat,defined_iff ht,
    everyPoint,ne_eq,(number e).injective.eq_iff,read_weight ht,transport_iff sp ht,duplicate_mat]
  simp only [flatten_mat,read_row ht,MapBlockLaws]
  rfl

set_option maxHeartbeats 1200000 in
theorem primrec_blockMaps : PrimrecPred fun p : Sample => blockMaps p.1 p.2.1 p.2.2 := by
  unfold blockMaps
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply PrimrecPred.and
    | apply prNe
    | apply implies
    | apply prIff
    | apply prTransport
    | apply pr_threshold
    | apply pr_weight
    | apply prRows
    | apply prItem
    | apply prFlat
    | apply prDuplicate
    | apply prWords
    | apply prDefined
    | apply prVec
    | apply prWidth
    | apply prRange
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right
    | exact Primrec.const _

end VCSimpler.FO.Auxiliary.EffectiveMaps
