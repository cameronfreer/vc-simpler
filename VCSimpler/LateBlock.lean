module

public import VCSimpler.DonorLift

/-! # Making a limit-stage donor minimal above a specified projection -/

@[expose] public section

namespace VCSimpler.Chart

variable {X : Type} [DecidableEq X] [Fintype X] {δ : Ordinal.{0}}

/-- A fresh block consumes any surplus survivors while keeping all stamps on
the root and all departures visible at the earlier stage. -/
theorem minimal_at_limit (C : Chart X δ) (hd : Order.IsSuccLimit δ) {η} (he : η < δ)
    {V : Finset X} (hv : C.tables.closed V) :
    ∃ D : Chart X δ, D.tables = C.tables ∧ D.tables.MinimalOver (finalTop D.label) V ∧
      (∀ x ∈ V, D.label x = C.label x) ∧ ∀ x, (D.label x).project η = (C.label x).project η := by
  classical
  obtain ⟨i,hi⟩ := Stamp.finite_visible hd C.label C.visible
  let β := max η i.val
  have hβ : β < δ := max_lt he i.property
  let F := C.project β hβ.le
  have same (x) : F.label x = C.label x :=
    Stamp.project_of_visible (show i.val ≤ β from le_max_right ..) (hi x)
  let T := finalTop F.label
  have lower (x : X) (_ : x ∈ T ∩ V) :
      (F.tables.grade T : ℕ∞) = min (⊤ : ℕ∞) (F.tables.grade T) := by simp
  obtain ⟨v,law,root,_,minimal,_⟩ := Tables.lift_block (p := F.tables) F.legal hv (B := T)
    (Tables.lawful_const F.legal _ (c := ⊤) le_top)
    (Or.inr (fun _ _ => rfl)) lower
  let G := F.appendBlock law
  let D := G.promote (Order.succ_le_iff.mpr hβ)
  refine ⟨D,rfl,?_,?_,?_⟩
  · change F.tables.MinimalOver (finalTop (F.appendBlock law).label) V
    rw [F.append_survivors law]; exact minimal
  · intro x hx
    change F.appendLabel v x = C.label x
    rw [← same x,appendLabel]
    cases stamp : F.label x with
    | some w => rfl
    | none =>
      have eq := root x (Finset.mem_inter.mpr ⟨mem_finalTop.mpr stamp,hx⟩)
      simp [eq,Stamp.depart]
  · intro x
    change (F.appendLabel v x).project η = _
    rw [← Stamp.project_project (show η ≤ β from le_max_left ..) (F.appendLabel v x),
      F.append_project,same]

end VCSimpler.Chart
