module

public import VCSimpler.FO.FacePathData

/-! # Permitted tables on light vertex sets along the prescribed path -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels

open Finset Unsigned UnsignedCode Auxiliary Auxiliary.DisjointBlock Prefix
open scoped Classical

private theorem empty_presentation {V : Type} [DecidableEq V] (n : ℕ) :
    Presentation n (baseData 0) (fun _ : Fin 0 => (∅ : Finset V)) := by
  refine ⟨Nat.zero_le _,admissible_empty,fun i _ _ => Fin.elim0 i,
    fun i => Fin.elim0 i,?_,?_⟩
  · intro B
    exact ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  · intro B _
    have eq : B = ∅ := eq_empty_iff_forall_notMem.mpr fun i => Fin.elim0 i
    simp [eq]

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n m : ℕ} [NeZero n]

/-- A transversal covering all edges on a light vertex set reads every
entry on that set, with the first point distinguished in the same mask. -/
theorem entry_iff_of_cover (h : L.cost 0 ≤ n) {s : Finset G}
    (tr : Transversal L.cost e n s) {U : Finset (Vert G n)}
    (light : mass L.cost e n U = 0)
    (cover : ∀ x, L.supportAt n x ⊆ U → ∃ k, F.pos s k = x)
    {a : Fin n → Finset (Vert G n)} (sub : univ.biUnion a ⊆ U) (i j : ℕ) :
    L.Entry n a i j ↔ ∃ b : Fin n → Fin (F.size s),
      (∀ r, a r = L.supportAt n (F.pos s (b r))) ∧
      i = (F.block s).grade (TableCode.mask b) ∧
      j = (F.block s).row (TableCode.mask b) (b 0) := by
  have zero : mass L.cost e n (univ.biUnion a) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← light]
    exact mass_le L.cost e le_rfl fun _ hg => sub hg
  rw [Entry,and_iff_right zero,← F.atlas.enumerate_eq (F.chart s)]
  simp only [enumerate,TableCode.mask,map_eq_image,image_image]
  constructor
  · rintro ⟨b,hb,grade,row⟩
    choose c hc using fun r => cover (b r) (by
      rw [← (hb r).2]
      exact (subset_biUnion_of_mem a (mem_univ r)).trans sub)
    obtain rfl : b = F.pos s ∘ c := funext fun r => (hc r).symm
    exact ⟨c,fun r => (hb r).2,grade,row⟩
  · rintro ⟨b,hb,grade,row⟩
    exact ⟨F.pos s ∘ b,fun r => ⟨L.in_face h tr _,hb r⟩,grade,row⟩

/-- S3 before encoding the vertices and thresholds. Below the starting
cost the empty block presents the table since no point is visible. -/
theorem permitted {v : Fin m → Vert G n} (inj : Function.Injective v)
    (light : mass L.cost e n (univ.image v) = 0) :
    Permitted (n := n) (m := m) admitted
      (fun a i j => L.Entry n (fun r => univ.image (v ∘ a r)) i.val j.val) := by
  by_cases h : L.cost 0 ≤ n
  · obtain ⟨s,tr,pres,cover⟩ := Prefix.induced (L.tags h) (L.present h) light
    apply pres.permitted inj
    intro a i j
    refine L.entry_iff_of_cover h tr light cover (a := fun r => univ.image (v ∘ a r))
      (biUnion_subset.mpr ?_) i.val j.val
    intro r _
    rw [← image_image]
    exact image_subset_image (subset_univ _)
  · apply (empty_presentation (V := Vert G n) n).permitted inj
    intro a i j
    constructor
    · rintro ⟨_,b,hb,_⟩
      exact (h (hb 0).1.1).elim
    · rintro ⟨b,_⟩
      exact Fin.elim0 (b 0)

end VCSimpler.FO.FacePool.Levels
