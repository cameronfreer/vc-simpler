module

public import VCSimpler.FO.FacePool
public import Mathlib.Data.Finset.Preimage

/-! # Pull a transversal view back to a finite block enumeration -/

@[expose] public section

namespace VCSimpler.FO.FacePool.View

open Finset

variable {I C X : Type*} [DecidableEq X] {S : Scheme I C}
  {pts : Finset X} {parts : Finset (Finset X)} {k : ℕ}
  {parts' : Finset (Finset (Fin k))} (T : View S pts parts)
  (e : Fin k ↪ X) (cover : univ.map e = pts)
  (mem : ∀ B, B ∈ parts' ↔ B.map e ∈ parts)

include T cover mem in
private theorem lift_part {A : Finset X} (ha : A ∈ parts) :
    ∃ B ∈ parts', A = B.map e := by
  obtain ⟨B, _, rfl⟩ := subset_map_iff.mp (show A ⊆ univ.map e by
    rw [cover]; exact T.inside ha)
  exact ⟨B, (mem B).mpr ha, rfl⟩

/-- Reindex the entire view, including the witnesses for the parent and
all proper superblocks. The original scheme and its slots are unchanged. -/
def enumerate : View S univ parts' where
  code B := T.code (B.map e)
  inside := fun _ => subset_univ _
  single := by
    intro i hi
    rw [mem, map_singleton]
    exact T.single (by rw [← cover]; exact (mem_map' e).mpr hi)
  inter := by
    intro A B ha hb
    rw [mem, map_inter]
    exact T.inter ((mem _).mp ha) ((mem _).mp hb)
  size := fun ha => (T.size ((mem _).mp ha)).trans (card_map e)
  faces := by
    intro s
    obtain ⟨A, ha, eq⟩ := T.faces s
    obtain ⟨B, hb, rfl⟩ := T.lift_part e cover mem ha
    exact ⟨B, hb, eq⟩
  face_iff := fun ha hb eq => map_subset_map.symm.trans
    (T.face_iff ((mem _).mp ha) ((mem _).mp hb) eq)
  upper_iff := fun ha hb ea eb hs => map_subset_map.symm.trans
    (T.upper_iff ((mem _).mp ha) ((mem _).mp hb) ea eb hs)
  complete := by
    intro A c d ha ec hd
    obtain ⟨B, hb, eq⟩ := T.complete ((mem _).mp ha) ec hd
    obtain ⟨D, hD, rfl⟩ := T.lift_part e cover mem hb
    exact ⟨D, hD, eq⟩
  boundary := by
    intro B c hb ec
    obtain ⟨D, hd, eq, sub, fresh⟩ := T.boundary ((mem _).mp hb) ec
    obtain ⟨A, ha, rfl⟩ := T.lift_part e cover mem hd
    refine ⟨A, ha, eq, map_subset_map.mp sub, ?_⟩
    intro i hi hn
    rw [map_singleton]
    exact fresh (e i) ((mem_map' e).mpr hi) (mt (mem_map' e).mp hn)

@[simp] theorem enumerate_code (B : Finset (Fin k)) :
    (T.enumerate e cover mem).code B = T.code (B.map e) := rfl

theorem enumerate_singleton (i : Fin k) :
    (T.enumerate e cover mem).code {i} = T.code {e i} := by
  rw [enumerate_code, map_singleton]

theorem enumerate_edges [Fintype I] [DecidableEq I] [Fintype C]
    {n : ℕ} (hn : S.plan.threshold ≤ n) :
    (T.enumerate e cover mem).edges hn = T.edges hn ∘ e := by
  funext i
  exact (T.enumerate e cover mem).coherent hn T (T.enumerate_singleton e cover mem i)

end VCSimpler.FO.FacePool.View
