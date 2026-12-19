module

public import VCSimpler.FO.FacePathLimit
public import VCSimpler.FO.UnsignedHeight

/-! # The unsigned system on the path limit

The point equivalence sends finite sets of run classes to finite sets
in the original atlas. A closed enumeration on the limit therefore
reads the same admissible block as its composite with the equivalence.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) [DecidableEq X] [DecidableEq L.Limit]

/-- Pull the atlas system back along the point equivalence of the path limit. -/
def limitSystem : Unsigned.System L.Limit where
  data := {
    part B := F.atlas.data.part (B.map L.limitEquiv.toEmbedding)
    grade B := F.atlas.data.grade (B.map L.limitEquiv.toEmbedding)
    row B a := F.atlas.data.row (B.map L.limitEquiv.toEmbedding) (L.limitEquiv a)
    empty := by rw [map_empty]; exact F.atlas.data.empty
    bound B := by simpa using F.atlas.data.bound (B.map L.limitEquiv.toEmbedding)
    positive ha := F.atlas.data.positive ((mem_map' L.limitEquiv.toEmbedding).mpr ha)
    le ha := F.atlas.data.le ((mem_map' L.limitEquiv.toEmbedding).mpr ha)
    outside ha := F.atlas.data.outside ((mem_map' L.limitEquiv.toEmbedding).not.mpr ha) }
  inter := by
    intro A B ha hb
    change F.atlas.data.part ((A ∩ B).map L.limitEquiv.toEmbedding)
    rw [map_inter]
    exact F.atlas.system.inter ha hb
  cover B := by
    obtain ⟨C,part,sub⟩ := F.atlas.system.cover (B.map L.limitEquiv.toEmbedding)
    refine ⟨C.map L.limitEquiv.symm.toEmbedding,?_,subset_map_symm.mpr sub⟩
    change F.atlas.data.part (L.limitEquiv.finsetCongr (L.limitEquiv.finsetCongr.symm C))
    rw [Equiv.apply_symm_apply]
    exact part
  admitted f closed := by
    change F.atlas.data.part ((univ.map f).map L.limitEquiv.toEmbedding) at closed
    rw [map_map] at closed
    have h := F.atlas.system.admitted (f.trans L.limitEquiv.toEmbedding) closed
    simp only [enumerate,map_map,Function.Embedding.trans_apply] at h ⊢
    exact h

/-- The identification of systems uses the same equivalence as the identification of points. -/
def limitIso : Unsigned.System.Iso L.limitSystem F.atlas.system where
  toEquiv := L.limitEquiv
  part _ := Iff.rfl
  grade _ := rfl
  row _ _ := rfl

theorem limitIso_toEquiv : L.limitIso.toEquiv = L.limitEquiv := rfl

theorem limitIso_apply (a : L.Limit) : L.limitIso a = L.limitEquiv a := rfl

end
end VCSimpler.FO.FacePool.Levels
