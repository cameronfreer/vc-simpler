module

public import VCSimpler.FO.FaceFamilyHeight
public import VCSimpler.FO.FaceTransportGrade

/-! # Reading generator cells from diagrams in ambient coordinates

The point coordinates of each local diagram may differ from those of
the union. Pulling back the cells transports the grade formula alone.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceFamily

open Finset UnsignedCode SupportGrade System.LinearLabels
open scoped Classical
noncomputable section

variable {ι Y : Type} [DecidableEq ι] [DecidableEq Y] {n : ℕ}
    (D : Diagram ι Y) (e : Fin n ↪ Y)

/-- Retain all cell indices and restrict the point coordinates along e. -/
def pull : Diagram ι (Fin n) where
  pred := D.pred
  irrefl := D.irrefl
  trans := D.trans
  cell j := univ.filter fun x => e x ∈ D.cell j
  data := enumerate D.data e
  overlap := by
    intro i j ne miss x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp (D.overlap ne miss
      (mem_inter.mpr ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩))
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

variable {D e} {I : Finset ι}

theorem pull_cell (cover : univ.map e = D.carrier I) {j : ι} (hj : j ∈ I) :
    ((pull D e).cell j).map e = D.cell j := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hx).2
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_map.mp (show y ∈ univ.map e from cover.symm ▸ D.cell_sub hj h)
    exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem pull_grade (hi : D.Ideal I) (cover : univ.map e = D.carrier I)
    (B : Finset (Fin n)) :
    (pull D e).grade I B = D.grade I (B.map e) := by
  have m : FaceTransport.Maps (pull D e) D I (Function.Embedding.refl ι) e :=
    ⟨hi,fun j _ => by simp [pull],fun _ hj => pull_cell cover hj,fun _ _ _ _ => rfl⟩
  simpa using m.grade B

variable {G X : Type} (F : FaceFamily G X) (gen : G ↪ X)

/-- Each face may be enumerated in its own ambient diagram as in
`FaceCompletion.Layout.block`. We require the generator cells only on
faces with at least two generators. -/
def Ambient : Prop :=
  ∀ s : Finset G, 1 < s.card →
    ∃ (Y ι : Type) (_ : DecidableEq Y) (_ : DecidableEq ι) (D : Diagram ι Y)
      (I : Finset ι) (e : Fin (F.size s) ↪ Y),
      D.Ideal I ∧ univ.map e = D.carrier I ∧
      (∀ B, (F.block s).grade B = D.grade I (B.map e)) ∧
      ∀ z ∈ s, ∃ j ∈ I, D.pred j = ∅ ∧
        ∃ x, D.cell j = {e x} ∧ F.pos s x = gen z

variable {F gen}

theorem Ambient.presented (h : F.Ambient gen) : F.Presented gen := by
  intro s hs
  obtain ⟨Y,ι,dy,di,T,H,f,ideal,cover,gr,seeds⟩ := h s hs
  refine ⟨ι,di,pull T f,H,ideal,funext fun B =>
    (gr B).trans (pull_grade ideal cover B).symm,?_⟩
  intro z hz
  obtain ⟨j,hj,pred,x,cell,eq⟩ := seeds z hz
  refine ⟨j,hj,pred,x,?_,eq⟩
  apply map_injective f
  rw [pull_cell cover hj,cell,map_singleton]

theorem Ambient.seeded {J : Type} [LinearOrder J] {l : X → Mark J}
    (h : F.Ambient gen) (copies : J → ℕ ↪ G)
    (stamp : ∀ i n, l (gen (copies i n)) = some (i,1)) :
    F.atlas.Seeded l :=
  h.presented.seeded copies stamp

theorem Ambient.exhausted [DecidableEq X] {α : Ordinal.{0}} {l : X → Mark α.ToType}
    (h : F.Ambient gen) (copies : α.ToType → ℕ ↪ G)
    (stamp : ∀ i n, l (gen (copies i n)) = some (i,1))
    (lab : ∀ s, Labelled (F.block s) (l ∘ F.pos s))
    (dep : ∀ s x, l (F.pos s x) ≠ none) :
    F.atlas.system.IsHeight α ∧ F.atlas.system.remaining α = ∅ :=
  h.presented.exhausted copies stamp lab dep

end
end VCSimpler.FO.Unsigned.FaceFamily
