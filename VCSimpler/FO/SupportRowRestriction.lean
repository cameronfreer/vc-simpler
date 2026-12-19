module

public import VCSimpler.FO.SupportRowFace

/-! # Preservation of completed faces and pieces under enumeration
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


variable {J : Type} {L : Records X J} {R : Family ι X}


variable {m n : ℕ} {f : Fin n ↪ X} {E : Diagram ι X} {K : Type} {M : Records X K}

theorem row_cell (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I) (roots : Roots D L I)
    (hj : j ∈ I) (b : B ⊆ D.cell j) : row D L I B = D.data.row B := by
  have bi := b.trans (D.cell_sub hj)
  have cuts := (valid_plan h l hi roots B bi).atCell h.coherent hi hj b
  have spec := row_spec h l hi roots bi
  funext x
  by_cases hx : x ∈ B
  · have test (t : ℕ) : t ≤ row D L I B x ↔ t ≤ D.data.row B x := by
      have cut := (spec.2.2 t).trans (congrFun cuts t)
      simpa only [Data.cuts,mem_filter,hx,true_and] using
        Iff.of_eq (congrArg (fun W => x ∈ W) cut)
    exact le_antisymm ((test _).mp le_rfl) ((test _).mpr le_rfl)
  rw [spec.2.1 _ hx,D.data.outside hx]

/-- An embedding into a larger retained face along any compatible
enumerations of its points. -/
def faceEmbedding (h : D.Ready) (l : L.OnCells D) (hi : D.Retained I) (roots : Roots D L I)
    (eq : univ.map f = D.carrier I) (hq : D.Retained Q) (qi : Q ⊆ I)
    (e : Fin m ↪ Fin n) (sub : univ.map (e.trans f) = D.carrier Q) :
    UnsignedCode.Embedding (face h l hq (roots.sub qi) (e.trans f) sub)
      (face h l hi roots f eq) where
  toEmbedding := e
  image_part := by
    change D.data.part ((univ.map e).map f)
    rw [map_map,sub]; exact hq.part
  part B := by simp only [face,map_map]
  grade B := by
    change D.grade I ((B.map e).map f) = D.grade Q (B.map (e.trans f))
    rw [map_map,D.grade_of_subset hq.ideal hi.ideal qi (mapped sub _)]
  row B x := by
    change row D L I ((B.map e).map f) (f (e x)) = row D L Q (B.map (e.trans f)) _
    rw [map_map,row_within h l hi.ideal roots hq.ideal qi (mapped sub _)]
    rfl

def cellEmbedding (h : D.Ready) (l : L.OnCells D) (hi : D.Retained I) (roots : Roots D L I)
    (eq : univ.map f = D.carrier I) (hj : j ∈ I) (e : Fin m ↪ Fin n)
    (sub : univ.map (e.trans f) = D.cell j) :
    UnsignedCode.Embedding (enumerate D.data (e.trans f)) (face h l hi roots f eq) where
  toEmbedding := e
  image_part := by
    change D.data.part ((univ.map e).map f)
    rw [map_map,sub]; exact (h.pieces j).part
  part B := by simp only [face,enumerate,map_map]
  grade B := by
    change D.grade I ((B.map e).map f) = D.data.grade (B.map (e.trans f))
    rw [map_map]
    exact h.coherent.grade_cell hi.ideal hj (by rw [← sub]; exact map_subset_map.mpr (subset_univ _))
  row B x := by
    have small : B.map (e.trans f) ⊆ D.cell j := by
      rw [← sub]; exact map_subset_map.mpr (subset_univ _)
    change row D L I ((B.map e).map f) (f (e x)) = D.data.row (B.map (e.trans f)) _
    rw [map_map,row_cell h l hi.ideal roots hj small]
    rfl

/-- A stored copy of a previously constructed face certifies the
completed-root premise. The larger diagram need not yet satisfy
`Ready`, since this can itself be used to check the root grades. -/
theorem root_of_enumeration (hq : D.Retained Q) (qp : Q ⊆ D.pred j)
    (eq : D.carrier Q = D.root j) (a : Agree D E L M Q)
    (h : E.Ready) (l : M.OnCells E) (he : E.Retained Q) (roots : Roots E M Q)
    (cover : univ.map f = E.carrier Q)
    (stored : enumerate D.data f = face h l he roots f cover) :
    RootRows D (plan D L) j := by
  have coverD := cover.trans (a.carrier (Subset.refl _)).symm
  apply root_of_face hq qp eq a
  · intro U u
    rw [← coverD] at u
    obtain ⟨V,_,rfl⟩ := subset_map_iff.mp u
    exact (congrArg (fun p => p.grade V) stored).symm
  · intro U u
    rw [← coverD] at u
    obtain ⟨V,_,rfl⟩ := subset_map_iff.mp u
    funext t
    rw [← face_cuts h l he roots cover,← stored]
    simp only [Data.cuts,enumerate,filter_map,Function.comp_def]
    rfl

end
end VCSimpler.FO.Unsigned.SupportRow
