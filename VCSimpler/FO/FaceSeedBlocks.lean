module

public import VCSimpler.FO.FaceSeedData
import VCSimpler.FO.FacePathTransport
import VCSimpler.FO.FacePathWeights

/-! # Block transport in the initial auxiliary structure

The transfer witnesses recover two families of lists in their respective
vertex sorts. Lightness on the input positions gives zero mass on their
union. The prescribed path then transports all selections and the full
row table, including the padded output list.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels.Placed

open Finset Unsigned Auxiliary Prefix
open scoped Classical

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)] (h : L.Placed)

include h

section Lists

variable {n : ℕ} [NeZero n]

/-- On embedded lists the witnesses to a row are forced by injectivity. -/
private theorem block_row (a : Family n (width n) (Vert G n)) (u v : Base G) :
    Row n (fun r => put G n ∘ a r) u v ↔
      ∃ i j, u = th G i ∧ v = th G j ∧ L.Entry n (fun r => univ.image (a r)) i j := by
  rw [h.row]
  constructor
  · rintro ⟨b,i,j,eq,hu,hv,entry⟩
    have same : a = b := funext fun r => funext fun k =>
      (put G n).injective (congrFun (congrFun eq r) k)
    subst b
    exact ⟨i,j,hu,hv,entry⟩
  · rintro ⟨i,j,hu,hv,entry⟩
    exact ⟨a,i,j,rfl,hu,hv,entry⟩

/-- The auxiliary diagonal test reads exactly the prescribed edge. -/
theorem block_edge_iff (a : Fin (width n) → Vert G n) :
    MapClause.EdgeAt n (put G n ∘ a) (th G 1) ↔ L.Edge n (univ.image a) := by
  refine (h.block_row (fun _ : Fin n => a) (th G 1) (th G 1)).trans ?_
  rw [← L.entry_const (n := n)]
  constructor
  · rintro ⟨i,j,hi,hj,entry⟩
    obtain rfl := th_inj hi
    obtain rfl := th_inj hj
    exact entry
  · exact fun entry => ⟨1,1,rfl,rfl,entry⟩

private theorem block_light (a : Family n (width n) (Vert G n))
    (light : ∀ i j : Fin n × Fin (width n),
      put G n (Function.uncurry a i) ≠ put G n (Function.uncurry a j) →
      Weight (n-1) (put G n (Function.uncurry a i)) (put G n (Function.uncurry a j)) (th G 0)) :
    mass L.cost e n (vertexUnion a) = 0 := by
  apply L.mass_eq_zero_iff_ne.mpr
  intro x hx y hy ne
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
  obtain ⟨l,_,rfl⟩ := mem_image.mp hj
  have w := light (i,k) (j,l) ((put G n).injective.ne ne)
  obtain ⟨u,v,eu,ev,_,t⟩ := (h.weight n _ _ _).mp w
  have hu : a i k = u := (put G n).injective eu
  have hv : a j l = v := (put G n).injective ev
  rw [hu,hv]
  exact th_inj t.symm

private theorem block_embedded (a : Family n (width n) (Vert G n))
    (b : Family n (width (n+1)) (Vert G (n+1)))
    (links : ∀ r, L.Link n (univ.image (a r)) (univ.image (b r)))
    (light : mass L.cost e n (vertexUnion a) = 0) :
    BlockTransport n (Base.path n) (th G 1) (fun r => put G n ∘ a r)
      (fun r => put G (n+1) ∘ b r) ∧
    ∀ u v, Row n (fun r => put G n ∘ a r) u v ↔
      Row (n+1) (Family.pad (fun r => put G (n+1) ∘ b r)) u v := by
  obtain ⟨forth,back,inj,table⟩ := L.block_transport (a := a) (b := b) links light
  have lift (f : Pick n (width n)) (g : Pick n (width (n+1)))
      (link : L.Link n (univ.image (Family.select a f)) (univ.image (Family.select b g))) :
      Auxiliary.transfer n (Base.path n) (put G n ∘ Family.select a f)
        (put G (n+1) ∘ Family.select b g) :=
    (h.tr n _ _ _).mpr ⟨Family.select a f,Family.select b g,rfl,rfl,rfl,link⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro f edge
    obtain ⟨g,link⟩ := forth f ((h.block_edge_iff (Family.select a f)).mp edge)
    exact ⟨g,lift f g link⟩
  · intro g edge
    obtain ⟨f,link⟩ := back g ((h.block_edge_iff (Family.select b g)).mp edge)
    exact ⟨f,lift f g link⟩
  · intro i eq
    rw [Set.range_comp,Set.range_comp] at eq ⊢
    exact congrArg (Set.image (put G n)) (inj i ((put G (n+1)).injective.image_injective eq))
  · intro u v
    refine (h.block_row a u v).trans (Iff.trans ?_ (h.block_row (Family.pad b) u v).symm)
    simp only [table]

end Lists

/-- S4 block laws at every positive source level of the seed structure. -/
theorem blocks (n : ℕ) [NeZero n] : MapBlockLaws n (Base G) := by
  intro z t s a y hs ht tr light
  obtain rfl := (h.threshold 0 s).mp hs
  obtain rfl := (h.threshold 1 t).mp ht
  choose b c node left right links using fun r => (h.tr n z (a r) (y r)).mp (tr r).1
  obtain rfl := node 0
  obtain rfl := funext left
  obtain rfl := funext right
  exact h.block_embedded b c links (h.block_light b light)

end VCSimpler.FO.FacePool.Levels.Placed
