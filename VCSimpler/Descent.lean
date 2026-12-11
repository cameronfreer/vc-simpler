module

public import VCSimpler.LabelSupports
public import Mathlib.Data.Finset.Max

/-! # Descent of the survivor masks across an arbitrary interval of stages -/

@[expose] public section

namespace VCSimpler

namespace Tables

variable {X : Type} [DecidableEq X] [Fintype X] {p : Tables X}

theorem survivors_thin_threshold {B r} (hr : p.Lawful B r) {t : ℕ} (ht : p.grade B ≤ t) :
    p.Thin (threshold B r ⊤) (threshold B r t) := by
  let maxOffset := B.sup (fun x => (r x).toNat)
  let bound := max (maxOffset+1) t
  rw [← threshold_eq_survivors B r (t := bound) ((Nat.lt_succ_self maxOffset).trans_le (le_max_left ..))]
  have later (n : ℕ) (hn : t ≤ n) : p.Thin (threshold B r n) (threshold B r t) := by
    induction n, hn using Nat.le_induction with
    | base => exact p.order.le_refl _
    | succ n h ih => exact p.order.le_trans _ _ _ (hr.step n (ht.trans h)) ih
  exact later bound (le_max_right ..)

theorem survivors_thin {B r} (hr : p.Lawful B r) : p.Thin (threshold B r ⊤) B :=
  p.order.le_trans _ _ _ (survivors_thin_threshold hr le_rfl) hr.start

end Tables

variable {X : Type} [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

namespace Chart

private def index : Stamp → Ordinal.{0}
  | none => 0
  | some (γ,_) => γ

private theorem interval {l : X → Stamp} {x η θ}
    (hx : x ∈ startingMask l η \ startingMask l θ) :
    η ≤ index (l x) ∧ index (l x) < θ := by
  obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hx
  simp only [mem_startingMask] at hs ht
  cases h : l x with
  | none => simp [h,Stamp.Present] at ht
  | some v => rcases v with ⟨γ,n⟩; simp [h,Stamp.Present] at hs ht; exact ⟨hs,ht⟩

theorem startingMask_thin (C : Chart X ξ) (θ : Ordinal.{0}) (hθ : θ ≤ ξ) {η} (he : η ≤ θ) :
    C.tables.Thin (startingMask C.label θ) (startingMask C.label η) := by
  classical
  induction θ using WellFoundedLT.induction with
  | ind θ ih =>
    let S := startingMask C.label η \ startingMask C.label θ
    have sub : startingMask C.label θ ⊆ startingMask C.label η := by
      rcases he.lt_or_eq with ht | rfl
      · exact fun x hx => mem_startingMask.mpr (Stamp.present_of_lt ht (mem_startingMask.mp hx)).1
      · exact fun _ hx => hx
    by_cases occupied : S.Nonempty
    · obtain ⟨z,hz,largest⟩ := S.exists_max_image (fun x => index (C.label x)) occupied
      let β := index (C.label z)
      obtain ⟨hb,lt⟩ := interval hz
      have endMask : startingMask C.label θ = Tables.threshold (startingMask C.label β)
          (fun x => (C.label x).offset β) ⊤ := by
        ext x
        rw [Tables.mem_threshold]
        constructor
        · intro hx
          obtain ⟨hp,ho⟩ := Stamp.present_of_lt lt (mem_startingMask.mp hx)
          exact ⟨mem_startingMask.mpr hp,ho.ge⟩
        · rintro ⟨hx,ho⟩
          by_contra left
          have present := mem_startingMask.mp hx
          have earlier : x ∈ startingMask C.label η := by
            rcases hb.lt_or_eq with h | eq
            · exact mem_startingMask.mpr (Stamp.present_of_lt h present).1
            · exact eq ▸ hx
          have maxAt := largest x (Finset.mem_sdiff.mpr ⟨earlier,left⟩)
          rcases stamp : C.label x with _ | ⟨γ,n⟩
          · simp [mem_startingMask,stamp,Stamp.Present] at left
          · change index (C.label x) ≤ β at maxAt
            rw [stamp] at present maxAt
            have eq : γ = β := le_antisymm maxAt present
            simp [stamp,Stamp.offset,eq] at ho
      rw [endMask]
      exact C.tables.order.le_trans _ _ _ (Tables.survivors_thin (C.blocks β (lt.trans_le hθ)))
        (ih β lt (lt.le.trans hθ) hb)
    · have eq : startingMask C.label θ = startingMask C.label η := Finset.Subset.antisymm sub
        (fun x hx => by_contra fun hn => occupied ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩⟩)
      rw [eq]; exact C.tables.order.le_refl _

theorem final_thin_start (C : Chart X ξ) {η} (hη : η ≤ ξ) :
    C.tables.Thin (finalTop C.label) (startingMask C.label η) := by
  have eq : finalTop C.label = startingMask C.label ξ := by
    rw [← C.top_after_projection le_rfl]
    exact congrArg finalTop (funext (fun x => (C.visible x).symm))
  rw [eq]
  exact C.startingMask_thin ξ le_rfl hη

end Chart
end VCSimpler
