module

public import VCSimpler.FO.FaceUnionHeight
public import VCSimpler.FO.FacePathSystem
public import VCSimpler.FO.FacePathUnique

/-! # Exhaustion at a prescribed ordinal on the path of hypergraphs

The height here is that of the unique system read from the path. To
obtain an auxiliary model one must also meet the extension axioms away
from the path and control the runs that use the additional edges.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Unsigned Cardinal Ordinal
open scoped Classical

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) [DecidableEq X] [DecidableEq L.Limit]

theorem reads_iff (s : Unsigned.System L.Limit) : L.Reads s ↔ s = L.limitSystem := by
  have h := L.reads_of_iso L.limitIso L.limitIso_apply
  exact ⟨fun hs => L.reads_unique hs h,fun eq => eq.symm ▸ h⟩

theorem reads_existsUnique : ∃! s, L.Reads s :=
  ⟨L.limitSystem,(L.reads_iff _).mpr rfl,fun _ h => (L.reads_iff _).mp h⟩

theorem reads_height {α : Ordinal.{0}} (ht : F.atlas.system.IsHeight α)
    (ex : F.atlas.system.remaining α = ∅) {s} (h : L.Reads s) :
    s.IsHeight α ∧ s.remaining α = ∅ := by
  rw [(L.reads_iff s).mp h]
  refine ⟨(L.limitIso.isHeight_iff α).mp ht,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  have mem := (L.limitIso.remaining_iff α x).mpr hx
  rw [ex] at mem
  exact mem

/-- Path realizability before imposing the auxiliary extension axioms. -/
def ExhaustedPath (α : Ordinal.{0}) : Prop :=
  ∃ (X : Type) (dec : DecidableEq X) (A : FaceFamily (α.ToType × ℕ) X),
    letI := dec
    ∃ (e : (α.ToType × ℕ) ↪ (ℕ → Fin 2)) (L : Levels A e),
      #L.Limit = α.card ∧ (∃! s, L.Reads s) ∧
      ∀ s, L.Reads s → s.IsHeight α ∧ s.remaining α = ∅

theorem exhausted_path {α : Ordinal.{0}} (large : ℵ₀ ≤ α.card) (small : α.card ≤ 𝔠) :
    ExhaustedPath α := by
  obtain ⟨X,dec,A,size,ht,ex,e,⟨L⟩⟩ := FaceBoundary.represented_height large small
  let _ := dec
  exact ⟨X,dec,A,e,L,(Cardinal.mk_congr L.limitEquiv).trans size,
    L.reads_existsUnique,fun _ h => L.reads_height ht ex h⟩

theorem exhausted_path_omega_one : ExhaustedPath ω₁ := by
  apply exhausted_path
  · rw [card_omega]
    exact aleph0_le_aleph _
  · rw [card_omega]
    exact aleph_one_le_continuum

end VCSimpler.FO.FacePool.Levels
