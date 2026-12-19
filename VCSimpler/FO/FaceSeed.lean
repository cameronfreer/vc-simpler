module

public import VCSimpler.FO.FaceSeedModel
public import VCSimpler.FO.FaceSeedOrder
public import VCSimpler.FO.FaceSeedWeights
public import VCSimpler.FO.FaceSeedTables
public import VCSimpler.FO.FaceSeedMaps
public import VCSimpler.FO.FaceSeedBlocks
public import VCSimpler.FO.FaceSeedTags
public import VCSimpler.FO.FacePathHeight
public import VCSimpler.FO.FaceWeightFull

/-! # The prescribed path as a structure for S1 through S4

The seed has a cofinal order, one marked node at each level and no
vertices beyond the slots and the generator tags. It supplies the
initial data for adding witnesses to the extension axioms S5.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Prefix
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n : ℕ}

open FirstOrder FirstOrder.Language Cardinal

namespace Placed
variable {L} [lang.Structure (Base G)] (h : L.Placed)
include h

theorem localLaws : LocalLaws (Base G) :=
  ⟨h.order,h.nodes,h.marks,h.weights,h.typing,h.tables,h.maps⟩

theorem finite (k : ℕ) : FiniteLaws k (Base G) MapBlockLaws :=
  ⟨FaceWeight.finiteOrder h.order k,h.nodes,h.weights,h.typing,h.tables,
    fun m _ _ => h.maps m,fun m _ _ => h.mapWeights m,fun m _ _ => h.blocks m⟩

theorem satisfies : Base G ⊨ localTheory ∪ mapWeightTheory ∪ mapBlockTheory := by
  rw [Theory.model_union_iff,Theory.model_union_iff,model_local_iff,model_mapWeight_iff,
    model_mapBlock_iff]
  exact ⟨⟨h.localLaws,h.mapWeights⟩,h.blocks⟩

end Placed

/-- There is a structure of the prescribed cardinality satisfying all
axioms through S4. Its vertex tables read the required deletion height. -/
theorem seed_at_height {α : Ordinal.{0}} (large : ℵ₀ ≤ α.card) (small : α.card ≤ 𝔠) :
    ∃ (X : Type) (dec : DecidableEq X) (A : FaceFamily (α.ToType × ℕ) X),
      letI := dec
      ∃ (e : (α.ToType × ℕ) ↪ (ℕ → Fin 2)) (L : Levels A e),
        letI := L.seed
        #(Base (α.ToType × ℕ)) = α.card ∧ L.Placed ∧
        (Base (α.ToType × ℕ) ⊨ localTheory ∪ mapWeightTheory ∪ mapBlockTheory) ∧
        L.placed.order.Cofinal ∧ MarkedPath (@Base.path (α.ToType × ℕ)) ∧
        #L.Limit = α.card ∧ (∃! s, L.Reads s) ∧
        ∀ s, L.Reads s → s.IsHeight α ∧ s.remaining α = ∅ := by
  obtain ⟨X,dec,A,e,L,size,unique,read⟩ := exhausted_path large small
  let _ := dec
  let _ := L.seed
  have gen := generator_card large
  have : Infinite (α.ToType × ℕ) := aleph0_le_mk_iff.mp (large.trans_eq gen.symm)
  exact ⟨X,dec,A,e,L,(Placed.base_card _).trans gen,L.placed,L.placed.satisfies,
    L.placed.cofinal,L.placed.path,size,unique,read⟩

end
end VCSimpler.FO.FacePool.Levels
