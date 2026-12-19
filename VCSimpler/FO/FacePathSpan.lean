module

public import VCSimpler.FO.FacePathData

/-! # Closure of light edge families along the prescribed path -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels

open Finset Unsigned UnsignedCode Auxiliary.DisjointBlock Prefix

section Presentation

variable {V W : Type} [DecidableEq V] [DecidableEq W] {k n m : ℕ}
  {p : Data (Fin k)} {u : Fin k → Finset V} {v : Fin k → Finset W}

private theorem span_le (P : Presentation n p u) (Q : Presentation m p v)
    (B : Finset (Fin k)) (i : Fin k) (sub : u i ⊆ B.biUnion u) :
    v i ⊆ B.biUnion v := by
  have part : p.part (Supports.closure v univ B) := (Q.trace_iff _).mpr ⟨B.biUnion v,rfl⟩
  have le : B ⊆ Supports.closure v univ B := Supports.subset_closure (subset_univ B)
  have mem := (P.part _).mp part i
    (sub.trans (biUnion_subset.mpr fun _ h => subset_biUnion_of_mem u (le h)))
  exact (Supports.mem_trace.mp mem).2

/-- The least part containing a set of indices is independent of the
level and the vertex type of the presentation. -/
theorem presentation_span (P : Presentation n p u) (Q : Presentation m p v)
    (B : Finset (Fin k)) (i : Fin k) :
    u i ⊆ B.biUnion u ↔ v i ⊆ B.biUnion v :=
  ⟨span_le P Q B i,span_le Q P B i⟩

end Presentation

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n : ℕ} {a : Finset X} {x : X}

/-- Every point whose edge lies in a light union is already visible. -/
theorem visible_of_span (h : L.cost 0 ≤ n)
    (light : mass L.cost e n (a.biUnion (L.supportAt n)) = 0)
    (sub : L.supportAt n x ⊆ a.biUnion (L.supportAt n)) : L.Visible n x := by
  obtain ⟨s,tr,_,cover⟩ := Prefix.induced (L.tags h) (L.present h) light
  obtain ⟨i,rfl⟩ := cover x sub
  exact L.in_face h tr i

/-- A light union spans the same points at the next level. Even in the
reverse direction, the tags force the point into the original face. -/
theorem link_span (h : L.cost 0 ≤ n)
    (light : mass L.cost e n (a.biUnion (L.supportAt n)) = 0) :
    L.supportAt n x ⊆ a.biUnion (L.supportAt n) ↔
      L.supportAt (n+1) x ⊆ a.biUnion (L.supportAt (n+1)) := by
  classical
  obtain ⟨s,tr,src,cover⟩ := Prefix.induced (L.tags h) (L.present h) light
  have inside : a ⊆ univ.map (F.pos s) := by
    intro y hy
    obtain ⟨i,eq⟩ := cover y (subset_biUnion_of_mem _ hy)
    exact mem_map.mpr ⟨i,mem_univ _,eq⟩
  have next := Nat.le_succ_of_le h
  have dst : Presentation (n+1) (F.block s) (L.supportAt (n+1) ∘ F.pos s) := by
    rw [L.support_eq next]
    exact L.later h tr
  have span (i : Fin (F.size s)) :
      L.supportAt n (F.pos s i) ⊆ a.biUnion (L.supportAt n) ↔
      L.supportAt (n+1) (F.pos s i) ⊆ a.biUnion (L.supportAt (n+1)) := by
    obtain ⟨B,_,rfl⟩ := subset_map_iff.mp inside
    rw [map_eq_image,image_biUnion,image_biUnion]
    exact presentation_span src dst B i
  constructor
  · intro sub
    obtain ⟨i,rfl⟩ := cover x sub
    exact (span i).mp sub
  · intro sub
    have xs : F.support x ⊆ s := by
      intro g hg
      obtain ⟨y,hy,mem⟩ := mem_biUnion.mp (sub ((L.tags next x g).mpr hg))
      exact (F.mem s y).mp (inside hy) ((L.tags next y g).mp mem)
    obtain ⟨i,_,rfl⟩ := mem_map.mp ((F.mem s x).mpr xs)
    exact (span i).mpr sub

end VCSimpler.FO.FacePool.Levels
