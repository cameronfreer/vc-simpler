module

public import VCSimpler.BlockLift
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Data.PNat.Basic

/-! # Stamps and countable-stage charts

A stamp survives all later projections that can see its block. The thinning
tables are independent of the stage.
-/

@[expose] public section

namespace VCSimpler

abbrev Stamp := Option (Ordinal.{0} × ℕ+)

namespace Stamp

/-- Forget departures in blocks at or above the cutoff. -/
noncomputable def project (η : Ordinal.{0}) : Stamp → Stamp
  | none => none
  | some (β, n) => if β < η then some (β, n) else none

def Present (β : Ordinal.{0}) : Stamp → Prop
  | none => True
  | some (γ, _) => β ≤ γ

noncomputable def offset (β : Ordinal.{0}) : Stamp → ℕ∞
  | none => ⊤
  | some (γ, n) => if γ = β then (n.val : ℕ∞) else ⊤

theorem project_eq_none {ξ : Ordinal.{0}} {s : Stamp} : project ξ s = none ↔ Present ξ s := by
  rcases s with _ | ⟨a,n⟩ <;> simp [project, Present]

theorem project_eq_some {ξ a : Ordinal.{0}} {s : Stamp} {n : ℕ+} :
    project ξ s = some (a,n) ↔ a < ξ ∧ s = some (a,n) := by
  rcases s with _ | ⟨b,m⟩
  · simp [project]
  by_cases hb : b < ξ <;> simp [project, hb] <;> grind

theorem project_project {η θ : Ordinal.{0}} (h : η ≤ θ) (s : Stamp) :
    project η (project θ s) = project η s := by
  rcases s with _ | ⟨γ, n⟩
  · rfl
  by_cases hg : γ < θ
  · simp [project, hg]
  · simp [project, hg, h.trans (le_of_not_gt hg)]

theorem present_project {β η : Ordinal.{0}} (h : β < η) (s : Stamp) :
    Present β (project η s) ↔ Present β s := by
  rcases s with _ | ⟨γ, n⟩
  · rfl
  by_cases hg : γ < η
  · simp [project, hg]
  · simp [project, hg, Present, h.le.trans (le_of_not_gt hg)]

theorem offset_project {β η : Ordinal.{0}} (h : β < η) (s : Stamp) :
    offset β (project η s) = offset β s := by
  rcases s with _ | ⟨γ, n⟩
  · rfl
  by_cases hg : γ < η
  · simp [project, hg]
  · have hne : γ ≠ β := fun he => hg (he ▸ h)
    simp [project, hg, offset, hne]

end Stamp

variable {splitParts : Prop} [policy : PartPolicy splitParts]

variable {α : Type} [DecidableEq α] [Fintype α]

noncomputable def startingMask (l : α → Stamp) (β : Ordinal.{0}) : Finset α := by
  classical
  exact Finset.univ.filter fun x => (l x).Present β

noncomputable def finalTop (l : α → Stamp) : Finset α := by
  classical
  exact Finset.univ.filter fun x => l x = none

structure Chart (α : Type) [DecidableEq α] [Fintype α] (ξ : Ordinal.{0}) where
  tables : Tables α
  legal : tables.Legal
  label : α → Stamp
  visible (x : α) : (label x).project ξ = label x
  blocks (β : Ordinal.{0}) : β < ξ → tables.Lawful (startingMask label β)
    (fun x => (label x).offset β)

namespace Chart

variable {ξ : Ordinal.{0}}

noncomputable def project (C : Chart α ξ) (η : Ordinal.{0}) (hη : η ≤ ξ) : Chart α η where
  tables := C.tables
  legal := C.legal
  label x := (C.label x).project η
  visible x := Stamp.project_project le_rfl _
  blocks β hβ := by
    have eqS : startingMask (fun x => (C.label x).project η) β = startingMask C.label β := by
      ext x
      simp [startingMask, Stamp.present_project hβ]
    simpa only [eqS, Stamp.offset_project hβ] using C.blocks β (hβ.trans_le hη)

theorem project_project (C : Chart α ξ) {η θ} (hθ : θ ≤ ξ) (hη : η ≤ θ) :
    (C.project θ hθ).project η hη = C.project η (hη.trans hθ) := by
  simp only [project, Stamp.project_project hη]

theorem top_after_projection (C : Chart α ξ) {η} (hη : η ≤ ξ) :
    finalTop (C.project η hη).label = startingMask C.label η := by
  classical
  ext x
  simp only [finalTop, startingMask, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Stamp.project_eq_none

theorem ext_tables_label {ξ : Ordinal.{0}} {C D : Chart α ξ}
    (ht : C.tables = D.tables) (hl : C.label = D.label) : C = D := by
  cases C
  cases D
  cases ht
  cases hl
  rfl

end Chart
end VCSimpler
