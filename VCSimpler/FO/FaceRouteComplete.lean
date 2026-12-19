module

public import VCSimpler.FO.FaceRouteData
import VCSimpler.FO.FaceSeedMaps

/-! # Completeness of a carried face in the ambient structure

At sufficiently late levels the support of a face contains no extra
edges. Every list on the carried vertices lifts position by position to
the seed. Reflection of its diagonal row reduces the edge test to
fullness of the original face.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {G X M : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)]
  [lang.Structure M] [DecidableEq M]

variable (f : Base G ↪[lang] M) (h : L.Placed) (l : Laws M)

include h l

omit [DecidableEq M] in
private theorem complete_edge_pull {n : ℕ} [NeZero n] (b : Fin (width n) → Vert G n) :
    MapClause.EdgeAt n (atVertex f n ∘ b) (l.order.value 1) ↔ L.Edge n (univ.image b) := by
  let a := put G n ∘ b
  let t := th G 1
  have packed : UnsignedCode.ForRule.pack .factorial (fun _ : Fin n => f ∘ a) (f t) (f t) =
      f ∘ UnsignedCode.ForRule.pack .factorial (fun _ : Fin n => a) t t := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [UnsignedCode.ForRule.pack,Function.uncurry]
    | right i => simp [UnsignedCode.ForRule.pack]
  have pull : MapClause.EdgeAt n (f ∘ a) (f t) ↔ MapClause.EdgeAt n a t := by
    unfold MapClause.EdgeAt Row
    rw [packed,f.map_rel]
  rw [← sent_value f h l 1]
  refine pull.trans ((h.edge n a).trans ?_)
  constructor
  · rintro ⟨c,eq,edge⟩
    have same : b = c := (put G n).injective.comp_left eq
    exact same.symm ▸ edge
  · exact fun edge => ⟨b,rfl,edge⟩

/-- On the union of the carried vertices, the ambient diagonal test
recognizes exactly the supports of the enumerated points of the face. -/
theorem carried_complete (s : Finset G) :
    ∃ N, ∀ n ≥ N, ∀ [NeZero n] (a : Fin (width n) → M),
      univ.image a ⊆ univ.biUnion (carried f L n ∘ F.pos s) →
      (MapClause.EdgeAt n a (l.order.value 1) ↔
        ∃ i, univ.image a = carried f L n (F.pos s i)) := by
  let A := univ.map (F.pos s)
  have part : F.atlas.data.part A := (F.atlas.part_map (F.chart s) univ).mp (F.adm s).laws.whole
  obtain ⟨N,read⟩ := L.eventually_read A
  refine ⟨N,?_⟩
  intro n hn nz a sub
  obtain ⟨vis,_,test,_⟩ := read n hn
  have full := test.mpr part
  have lift (k : Fin (width n)) :
      ∃ v ∈ (A.image (L.supportAt n)).biUnion id, atVertex f n v = a k := by
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp (sub (mem_image_of_mem a (mem_univ k)))
    obtain ⟨v,hv,eq⟩ := mem_map.mp mem
    have pos : F.pos s i ∈ A := mem_map_of_mem _ hi
    exact ⟨v,mem_biUnion.mpr ⟨_,mem_image_of_mem (L.supportAt n) pos,hv⟩,eq⟩
  choose b inside eq using lift
  have repr : a = atVertex f n ∘ b := funext fun k => (eq k).symm
  have image : univ.image (atVertex f n ∘ b) = (univ.image b).map (atVertex f n) := by
    rw [map_eq_image,image_image]
  rw [repr,complete_edge_pull f h l,image]
  constructor
  · intro edge
    have small : univ.image b ⊆ (A.image (L.supportAt n)).biUnion id := by
      rintro v hv
      obtain ⟨k,_,rfl⟩ := mem_image.mp hv
      exact inside k
    obtain ⟨x,hx,hit⟩ := mem_image.mp (full _ edge small)
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact ⟨i,congrArg (Finset.map (atVertex f n)) hit.symm⟩
  · rintro ⟨i,hit⟩
    exact ⟨F.pos s i,vis _ (mem_map_of_mem _ (mem_univ i)),map_injective (atVertex f n) hit⟩

end
end VCSimpler.FO.FacePool.Levels
