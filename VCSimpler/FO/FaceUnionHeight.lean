module

public import VCSimpler.FO.FaceUnionExistence
public import VCSimpler.FO.FaceUnionGenerators
public import VCSimpler.FO.FaceUnionTrace

/-! # Prescribed deletion heights and their simultaneous finite presentations

The construction of the system works at every infinite ordinal. Embedding
the generators into binary sequences is the only step here that uses
the bound by the continuum. The resulting levels describe the prescribed
path, before the first-order extension axioms are imposed.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Cardinal FacePool
open scoped Classical

variable {α : Ordinal.{0}}

/-- A system of size |α| exhausted at exactly α, with the finite support
geometry needed to realize its blocks simultaneously. -/
theorem exhausted_faces (large : ℵ₀ ≤ α.card) :
    ∃ (X : Type) (dec : DecidableEq X) (A : FaceFamily (α.ToType × ℕ) X),
      letI := dec
      #X = α.card ∧ A.atlas.system.IsHeight α ∧ A.atlas.system.remaining α = ∅ ∧
      Nonempty (Shape A) := by
  obtain ⟨F,good,sub,old⟩ := exists_patches (Prod.fst : α.ToType × ℕ → α.ToType)
  let A := assembled F Prod.fst good sub
  obtain ⟨gen,L,amb,stamp,dep⟩ := assembled_generators F good sub
  let _ : DecidableEq (AssembledPoint F) :=
    fun x y => Subtype.instDecidableEq x y
  obtain ⟨_,ht,last⟩ := FaceFamily.exhausted_of_faces L amb stamp dep
  have size := generator_card large
  have : Infinite (α.ToType × ℕ) := aleph0_le_mk_iff.mp (large.trans_eq size.symm)
  exact ⟨AssembledPoint F,inferInstance,A,(A.card_eq gen).trans size,ht,last,
    ⟨Shape.of_traces A faceSize rfl rfl faceSize_mono (assembled_padded F Prod.fst good sub)
      (assembled_traces F Prod.fst good sub old)⟩⟩

/-- For every allowed infinite height there is a system of exactly
that height represented on one sequence of hypergraph levels. -/
theorem represented_height (large : ℵ₀ ≤ α.card) (small : α.card ≤ 𝔠) :
    ∃ (X : Type) (dec : DecidableEq X) (A : FaceFamily (α.ToType × ℕ) X),
      letI := dec
      #X = α.card ∧ A.atlas.system.IsHeight α ∧ A.atlas.system.remaining α = ∅ ∧
      ∃ e : (α.ToType × ℕ) ↪ (ℕ → Fin 2), Nonempty (Levels A e) := by
  obtain ⟨X,dec,A,size,ht,last,⟨shape⟩⟩ := exhausted_faces large
  exact ⟨X,dec,A,size,ht,last,shape.represent ((generator_card large).trans_le small)⟩

end VCSimpler.FO.Unsigned.FaceBoundary
