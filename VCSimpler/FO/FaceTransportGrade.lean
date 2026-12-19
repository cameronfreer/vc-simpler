module

public import VCSimpler.FO.SupportGrade

/-! # Transport of support grades along embeddings of ideals

The image of every predecessor ideal and every cell must be exact. The
ambient diagrams may have other points, cells and mixed grades.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceTransport
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι κ X Y : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq X] [DecidableEq Y]
  {D : Diagram ι X} {E : Diagram κ Y} {I Q : Finset ι} {j : ι}
  {f : X ↪ Y} {e : ι ↪ κ} {B A C U V : Finset X}

/-- A map of pieces and points on one ideal. Only the grades internal
to the pieces enter the grade formula. -/
structure Maps (D : Diagram ι X) (E : Diagram κ Y) (I : Finset ι)
    (e : ι ↪ κ) (f : X ↪ Y) : Prop where
  ideal : D.Ideal I
  pred : ∀ j ∈ I, (D.pred j).map e = E.pred (e j)
  cell : ∀ j ∈ I, (D.cell j).map f = E.cell (e j)
  localGrade : ∀ j ∈ I, ∀ B ⊆ D.cell j, D.data.grade B = E.data.grade (B.map f)

namespace Maps

theorem sub (h : Maps D E I e f) (hq : D.Ideal Q) (qi : Q ⊆ I) : Maps D E Q e f :=
  ⟨hq,fun j hj => h.pred j (qi hj),fun j hj => h.cell j (qi hj),
    fun j hj => h.localGrade j (qi hj)⟩

theorem ideal_iff (h : Maps D E I e f) (qi : Q ⊆ I) :
    D.Ideal Q ↔ E.Ideal (Q.map e) := by
  constructor
  · intro id k hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    rw [← h.pred j (qi hj)]
    exact map_subset_map.mpr (id hj)
  · intro id j hj
    apply (map_subset_map (f := e)).mp
    rw [h.pred j (qi hj)]
    exact id ((mem_map' e).mpr hj)

theorem imageIdeal (h : Maps D E I e f) : E.Ideal (I.map e) :=
  (h.ideal_iff (Subset.refl _)).mp h.ideal

theorem carrier (h : Maps D E I e f) (qi : Q ⊆ I) :
    (D.carrier Q).map f = E.carrier (Q.map e) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    obtain ⟨i,iq,xi⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨e i,(mem_map' e).mpr iq,?_⟩
    rw [← h.cell i (qi iq)]
    exact (mem_map' f).mpr xi
  · intro hy
    obtain ⟨k,hk,yk⟩ := mem_biUnion.mp hy
    obtain ⟨i,iq,rfl⟩ := mem_map.mp hk
    rw [← h.cell i (qi iq)] at yk
    exact map_subset_map.mpr (D.cell_sub iq) yk

theorem root (h : Maps D E I e f) (hj : j ∈ I) :
    (D.root j).map f = E.root (e j) := by
  rw [Diagram.root,map_inter,h.cell j hj,h.carrier (h.ideal hj),h.pred j hj,Diagram.root]

theorem d (h : Maps D E I e f) (hj : j ∈ I) (B : Finset X) :
    D.d B j = E.d (B.map f) (e j) := by
  rw [Diagram.d,Diagram.d,h.localGrade j hj _ inter_subset_right,map_inter,h.cell j hj]

theorem a (h : Maps D E I e f) (hj : j ∈ I) (B : Finset X) :
    D.a B j = E.a (B.map f) (e j) := by
  rw [Diagram.a,Diagram.a,h.localGrade j hj _
    (inter_subset_right.trans (D.root_sub_cell j)),map_inter,h.root hj]

theorem active (h : Maps D E I e f) (B : Finset X) :
    (D.active I B).map e = E.active (I.map e) (B.map f) := by
  ext k
  constructor
  · intro hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    obtain ⟨ji,lt⟩ := D.mem_active.mp hj
    exact E.mem_active.mpr ⟨(mem_map' e).mpr ji,by rwa [← h.a ji,← h.d ji]⟩
  · intro hk
    obtain ⟨ki,lt⟩ := E.mem_active.mp hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ki
    exact (mem_map' e).mpr (D.mem_active.mpr ⟨hj,by rwa [h.a hj,h.d hj]⟩)

theorem principal (h : Maps D E I e f) (hj : j ∈ I) :
    (D.principal j).map e = E.principal (e j) := by
  rw [Diagram.principal,map_insert,h.pred j hj,Diagram.principal]

/-- Transport holds on all masks, even away from the carrier. -/
theorem grade (h : Maps D E I e f) (B : Finset X) :
    D.grade I B = E.grade (I.map e) (B.map f) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rw [D.grade_eq h.ideal,E.grade_eq h.imageIdeal,← h.active,sup_map]
    refine Finset.sup_congr rfl fun j aj => ?_
    have hj := (D.mem_active.mp aj).1
    have hp := h.ideal hj
    have prior := ih (D.pred j) ⟨hp,fun rev => D.irrefl j (rev hj)⟩
      (h.sub (D.ideal_pred j) hp)
    simp only [Function.comp_apply,Diagram.term,prior,h.pred j hj,h.a hj,h.d hj,
      ← h.active,← h.principal hj,← map_sdiff,card_map]

theorem grade_within (h : Maps D E I e f) {T : Finset κ} (ht : E.Ideal T)
    (it : I.map e ⊆ T) (b : B ⊆ D.carrier I) :
    D.grade I B = E.grade T (B.map f) := by
  rw [h.grade,E.grade_of_subset h.imageIdeal ht it (by
    rw [← h.carrier (Subset.refl _)]
    exact map_subset_map.mpr b : B.map f ⊆ E.carrier (I.map e))]

end Maps

end
end VCSimpler.FO.Unsigned.FaceTransport
