module

public import VCSimpler.ChartEmbedding
public import VCSimpler.JoinInput

/-! # Placing a finite chart inside the point set of a binary union -/

@[expose] public section

namespace VCSimpler.Chart

variable {splitParts : Bool} [policy : PartPolicy splitParts]

variable {A X : Type} [DecidableEq A] [Fintype A] [DecidableEq X]
  {ξ : Ordinal.{0}}

def carrier (e : A ↪ X) := Finset.univ.map e

noncomputable def ontoCarrier (e : A ↪ X) : A ≃ carrier e :=
  Equiv.ofBijective (fun x => ⟨e x,Finset.mem_map_of_mem _ (Finset.mem_univ x)⟩)
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h),fun y => by
      obtain ⟨x,_,hx⟩ := Finset.mem_map.mp y.property
      exact ⟨x,Subtype.ext hx⟩⟩

noncomputable def onImage (c : Chart A ξ) (e : A ↪ X) := c.reindex (ontoCarrier e).symm

noncomputable def piece (c : Chart A ξ) (e : A ↪ X) : Piece X where
  points := carrier e
  tables := (c.onImage e).tables
  legal := (c.onImage e).legal

theorem image_embeds (c : Chart A ξ) (e : A ↪ X) : c.Embeds (c.onImage e) (ontoCarrier e).toEmbedding :=
  (c.reindex_embeds (ontoCarrier e).symm).inverse _

theorem cut_map (c : Chart A ξ) (e : A ↪ X) (S : Finset A) :
    (c.piece e).cut (S.map e) = S.map (ontoCarrier e).toEmbedding := by
  change (S.map e).subtype (· ∈ carrier e) = _
  ext x
  simp only [Finset.mem_subtype]
  rw [Finset.mem_map,Finset.mem_map]
  exact ⟨fun ⟨z,hz,he⟩ => ⟨z,hz,Subtype.ext he⟩,
    fun ⟨z,hz,he⟩ => ⟨z,hz,congrArg Subtype.val he⟩⟩

theorem piece_closed (c : Chart A ξ) (e : A ↪ X) (S : Finset A) :
    (c.piece e).closed (S.map e) ↔ c.tables.closed S := by
  refine ⟨fun h => (c.image_embeds e).closed S |>.mpr ?_,fun h => ⟨Finset.map_subset_map.mpr
    (Finset.subset_univ S),?_⟩⟩
  · rw [← c.cut_map e]; exact h.2
  · rw [c.cut_map]; exact ((c.image_embeds e).closed S).mp h

theorem piece_order (c : Chart A ξ) (e : A ↪ X) (S T : Finset A) :
    (c.piece e).thin (S.map e) (T.map e) ↔ c.tables.Thin S T := by
  unfold Piece.thin
  rw [c.cut_map,c.cut_map]
  exact ((c.image_embeds e).order S T).symm

theorem piece_row (c : Chart A ξ) (e : A ↪ X) (S : Finset A) {x} (hx : x ∈ S) :
    (c.piece e).row (S.map e) (e x) = c.tables.row S x := by
  change (c.piece e).row _ ((ontoCarrier e x).val) = _
  rw [(c.piece e).row_on (S.map e) (ontoCarrier e x),c.cut_map]
  exact ((c.image_embeds e).row S x hx).symm

theorem image_label (c : Chart A ξ) (e : A ↪ X) (x : A) :
    (c.onImage e).label (ontoCarrier e x) = c.label x := ((c.image_embeds e).label x).symm

end VCSimpler.Chart
