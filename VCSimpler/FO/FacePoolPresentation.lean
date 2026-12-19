module

public import VCSimpler.FO.FacePool
public import VCSimpler.FO.AuxiliaryDisjointBlock

/-! # Simultaneous slots as presentations of admitted tables -/

@[expose] public section

namespace VCSimpler.FO.FacePool.View

open Finset UnsignedCode Auxiliary.DisjointBlock
open scoped Classical

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] {S : Scheme I C}
  {n k : ℕ} {parts : Finset (Finset (Fin k))}
  (T : View S univ parts) (hn : S.plan.threshold ≤ n)

/-- Keep the common slots, including unused positions, when passing to the
auxiliary theory's S3 interface. -/
theorem presentation {p : Data (Fin k)} (hp : Admissible p)
    (mem : ∀ B, B ∈ parts ↔ p.part B) :
    Presentation n p (T.edges hn) := by
  have b := T.block hn
  refine ⟨by simpa using b.bound, hp, fun i j h => T.edges_injOn hn (mem_univ i) (mem_univ j) h,
    fun i => T.edge_card hn (mem_univ i), ?_, fun B h => T.union_card hn ((mem B).mpr h)⟩
  intro B
  rw [← mem]
  constructor
  · intro hb i sub
    exact b.closure_le hb (Subset.refl B) (mem_filter.mpr ⟨mem_univ i, sub⟩)
  · intro h
    refine (T.part_iff_trace hn).mpr ⟨B.biUnion (T.edges hn), ?_⟩
    ext i
    exact ⟨fun hi => h i (mem_filter.mp hi).2, fun hi =>
      mem_filter.mpr ⟨mem_univ _, subset_biUnion_of_mem _ hi⟩⟩

end VCSimpler.FO.FacePool.View
