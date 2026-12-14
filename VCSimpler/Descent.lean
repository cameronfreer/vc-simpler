module

public import VCSimpler.LabelSupports
public import VCSimpler.LimitStamps
public import VCSimpler.Successor

/-! # Descent of the survivor masks across an arbitrary interval of stages -/

@[expose] public section

namespace VCSimpler

variable {splitParts : Bool} [policy : PartPolicy splitParts]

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

theorem top_eq_last_threshold (D : Chart X (Order.succ ξ)) :
    finalTop D.label = Tables.threshold (startingMask D.label ξ) (fun i => (D.label i).offset ξ) ⊤ := by
  ext i
  simp only [mem_finalTop,Tables.mem_threshold,mem_startingMask,top_le_iff]
  constructor
  · intro h; simp [h,Stamp.Present,Stamp.offset]
  · rintro ⟨hp,h⟩
    rcases Stamp.offset_at_successor (D.visible i) hp with done | ⟨n,hn⟩
    · exact done
    · simp [hn,Stamp.offset] at h

theorem final_thin_start (C : Chart X ξ) {η} (hη : η < ξ) :
    C.tables.Thin (finalTop C.label) (startingMask C.label η) := by
  induction ξ using SuccOrder.limitRecOn with
  | isMin _ h => exact (h.not_lt hη).elim
  | succ θ _ ih =>
    rw [C.top_eq_last_threshold]
    have step := Tables.survivors_thin (C.blocks θ (Order.lt_succ θ))
    rcases (Order.lt_succ_iff.mp hη).eq_or_lt with rfl | lt
    · exact step
    have h := ih (C.project θ (Order.le_succ θ)) lt
    rw [C.top_after_projection,← (C.project θ (Order.le_succ θ)).top_after_projection lt.le,
      C.project_project, C.top_after_projection] at h
    exact C.tables.order.le_trans _ _ _ step h
  | isSuccLimit θ hl ih =>
    obtain ⟨j,hj⟩ := Stamp.finite_visible hl C.label C.visible
    have small := max_lt (hl.succ_lt hη) j.property
    have h := ih _ small (C.project _ small.le) ((Order.lt_succ η).trans_le (le_max_left ..))
    have same : (C.project _ small.le).label = C.label :=
      funext fun x => Stamp.project_of_visible (le_max_right ..) (hj x)
    rwa [same] at h

end Chart
end VCSimpler
