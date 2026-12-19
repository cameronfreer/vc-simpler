module

public import VCSimpler.FO.FacePathLimit
public import VCSimpler.FO.FacePathWeights
public import VCSimpler.FO.FacePathEntry

/-! # Reading the system from the prescribed path

Closure is detectable on the current vertices as soon as the union
is light. The test quantifies over all edges at that level. It does
not require a choice of face, nor does it mention the generator tags.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.DisjointBlock Prefix
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n : ℕ}

variable [DecidableEq X]

/-- A family contains every edge on the union of its vertices. -/
def Full (n : ℕ) (a : Finset (Finset (Vert G n))) : Prop :=
  ∀ E, L.Edge n E → E ⊆ a.biUnion id → E ∈ a

theorem part_iff_full (hn : L.cost 0 ≤ n) (A : Finset X)
    (light : mass L.cost e n (A.biUnion (L.supportAt n)) = 0) :
    F.atlas.data.part A ↔ L.Full n (A.image (L.supportAt n)) := by
  obtain ⟨s,tr,src,cover⟩ := Prefix.induced (L.tags hn) (L.present hn) light
  have inside : A ⊆ univ.map (F.pos s) := by
    intro y hy
    obtain ⟨i,eq⟩ := cover y (subset_biUnion_of_mem _ hy)
    exact mem_map.mpr ⟨i,mem_univ _,eq⟩
  obtain ⟨B,_,rfl⟩ := subset_map_iff.mp inside
  rw [← F.atlas.part_map (F.chart s),src.part,Full,map_eq_image,image_image,image_biUnion]
  rw [map_eq_image,image_biUnion] at cover
  constructor
  · rintro part _ ⟨x,_,rfl⟩ sub
    obtain ⟨i,rfl⟩ := cover x sub
    exact mem_image_of_mem _ (part i sub)
  · intro full i hi
    have edge : L.Edge n (L.supportAt n (F.pos s i)) :=
      ⟨_,L.in_face hn tr i,rfl⟩
    obtain ⟨j,hj,eq⟩ := mem_image.mp (full _ edge hi)
    exact src.inj eq ▸ hj

/-- Every finite subset, closed or otherwise, eventually has the correct
closure test and all its sublists read the correct grades and row entries. -/
theorem eventually_read (A : Finset X) :
    ∃ N, ∀ n ≥ N, (∀ x ∈ A, L.Visible n x) ∧
      mass L.cost e n (A.biUnion (L.supportAt n)) = 0 ∧
      (L.Full n (A.image (L.supportAt n)) ↔ F.atlas.data.part A) ∧
      ∀ [NeZero n] (b : Fin n → X), (∀ r, b r ∈ A) → ∀ i j,
        L.Entry n (L.supportAt n ∘ b) i j ↔
          i = F.atlas.data.grade (univ.image b) ∧
          j = F.atlas.data.row (univ.image b) (b 0) := by
  obtain ⟨N,h⟩ := L.eventually_family A id
  refine ⟨max (L.cost 0) N,fun n hn => ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp hn
  obtain ⟨vis,light⟩ := h n hi
  refine ⟨vis,light,(L.part_iff_full lo A light).symm,?_⟩
  intro nz b hb i j
  apply L.entry_iff_of_list (x := b) _ (fun r => ⟨vis _ (hb r),rfl⟩)
  have sub : univ.biUnion (L.supportAt n ∘ b) ⊆ A.biUnion (L.supportAt n) := by
    intro v hv
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨b r,hb r,hr⟩
  exact L.mass_eq_zero_iff.mpr fun x hx y hy =>
    L.mass_eq_zero_iff.mp light x (sub hx) y (sub hy)

end
end VCSimpler.FO.FacePool.Levels
