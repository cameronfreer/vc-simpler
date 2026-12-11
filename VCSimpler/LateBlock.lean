module

public import VCSimpler.DonorLift

/-! # One spare offset suffices to extend a match between adjacent stages. -/

public section

namespace VCSimpler
open Tables

variable {X : Type} [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

/-- Keep every finite offset. Surplus survivors leave after the last finite test. -/
theorem Tables.Lawful.minimize {p : Tables X} {B r} (law : p.Lawful B r)
    (legal : p.Legal) (V : Finset X) :
    ∃ v, p.Lawful B v ∧ (∀ x ∈ B ∩ V, v x = r x) ∧ p.MinimalOver (threshold B v ⊤) V := by
  let T := threshold B r ⊤
  obtain ⟨S,hs,trace,hm⟩ := exists_minimal_trace (p := p) (V := V) (B := T)
    (R := T ∩ V) ⟨T,p.order.le_refl _,rfl⟩
  have sub := subset_of_thin legal hs
  let N := max (p.grade B) (B.sup fun x => (r x).toNat) + 1
  have large : B.sup (fun x => (r x).toNat) < N := Nat.lt_succ_of_le (le_max_right ..)
  have grade : p.grade B ≤ N := Nat.le_succ_of_le (le_max_left ..)
  let v (x) := if x ∈ S then r x else min (r x) (N : ℕ∞)
  have through {t : ℕ} (ht : t ≤ N) : threshold B v t = threshold B r t := by
    ext x
    have le := ENat.natCast_le_natCast.mpr ht
    by_cases hx : x ∈ S <;> simp [v,hx,le_min_iff,le]
  have after {t : ℕ∞} (ht : (N : ℕ∞) < t) : threshold B v t = S := by
    ext x
    by_cases hx : x ∈ S
    · obtain ⟨hb,ho⟩ := mem_threshold.mp (sub hx)
      simp [v,hx,hb,top_le_iff.mp ho]
    · simp [v,hx,le_min_iff,ht.not_ge]
  refine ⟨v,⟨?_,?_,?_⟩,?_,by rw [after (ENat.natCast_lt_top _)]; exact hm⟩
  · have cap : (fun x => min (v x) (p.grade B : ℕ∞)) =
        fun x => min (r x) (p.grade B : ℕ∞) := by
      funext x
      unfold v
      split <;> simp [min_assoc,min_eq_right (ENat.natCast_le_natCast.mpr grade)]
    rw [cap]; exact law.cap
  · rw [through grade]; exact law.start
  · intro t ht
    rcases lt_trichotomy t N with lt | rfl | gt
    · rw [through lt,through lt.le]; exact law.step t ht
    · rw [after (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _)),through le_rfl,
        threshold_eq_survivors B r large]
      exact hs
    · rw [after (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_of_lt gt)),
        after (ENat.natCast_lt_natCast.mpr gt)]
      exact p.order.le_refl _
  · intro x hx
    unfold v
    split
    · rfl
    · rename_i out
      apply min_eq_left
      by_contra! big
      apply out
      have h : x ∈ threshold B r N ∩ V :=
        Finset.mem_inter.mpr ⟨mem_threshold.mpr ⟨(Finset.mem_inter.mp hx).1,big.le⟩,(Finset.mem_inter.mp hx).2⟩
      rw [threshold_eq_survivors B r large,← trace] at h
      exact (Finset.mem_inter.mp h).1

theorem Chart.minimal_at_successor (C : Chart X (Order.succ ξ)) (V : Finset X) :
    ∃ D : Chart X (Order.succ ξ), D.tables = C.tables ∧ D.tables.MinimalOver (finalTop D.label) V ∧
      (∀ x ∈ V, D.label x = C.label x) ∧ ∀ x, (D.label x).project ξ = (C.label x).project ξ := by
  let F := C.project ξ (Order.le_succ ξ)
  have law : F.tables.Lawful (finalTop F.label) (fun x => (C.label x).offset ξ) := by
    rw [C.top_after_projection]; exact C.blocks ξ (Order.lt_succ ξ)
  obtain ⟨v,hv,root,hm⟩ := law.minimize F.legal V
  refine ⟨F.appendBlock hv,rfl,?_,?_,F.append_project v⟩
  · rw [F.append_survivors]; exact hm
  · intro x hx
    apply Stamp.successor_ext ((F.appendBlock hv).visible _) (C.visible _) (F.append_project v x)
    intro hp
    have top := mem_finalTop.mpr ((F.append_project v x).symm.trans (Stamp.project_eq_none.mpr hp))
    exact (F.append_offset hv top).trans (root x (Finset.mem_inter.mpr ⟨top,hx⟩))

end VCSimpler
