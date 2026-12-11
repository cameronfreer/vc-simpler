module

public import VCSimpler.Stage

/-! # Eventual point stamps and simultaneous stabilization on finite charts -/

@[expose] public section

namespace VCSimpler.Stamp

theorem eq_of_project_some {η : Ordinal.{0}} {s : Stamp} {v}
    (h : project η s = some v) : s = some v := by
  cases s with
  | none => cases h
  | some w => rcases w with ⟨γ,n⟩; simp only [project] at h; split at h <;> simp_all

theorem project_of_visible {η ξ : Ordinal.{0}} (h : η ≤ ξ) {s : Stamp} (he : project η s = s) :
    project ξ s = s := by
  rcases s with _ | ⟨β,n⟩
  · rfl
  · have hb : β < η := by simpa [project] using he
    simp [project,hb.trans_le h]

variable {δ : Ordinal.{0}} (s : Set.Iio δ → Stamp)

noncomputable def atLimit : Stamp := by
  classical
  exact if h : ∃ v, ∃ i, s i = some v then some h.choose else none

theorem atLimit_spec (h : ∃ v, ∃ i, s i = some v) : ∃ i, s i = atLimit s := by
  classical
  simpa only [atLimit,dite_eq_left h] using h.choose_spec

theorem atLimit_project (proj : ∀ i j : Set.Iio δ, i ≤ j → project i (s j) = s i) (i : Set.Iio δ) :
    project i (atLimit s) = s i := by
  classical
  by_cases h : ∃ v, ∃ i, s i = some v
  · obtain ⟨j,hj⟩ := h.choose_spec
    simp only [atLimit,dite_eq_left h]
    rcases le_total i j with le | le
    · exact hj ▸ proj i j le
    · have hi := eq_of_project_some ((proj j i le).trans hj)
      rw [← hi]; exact proj i i le_rfl
  · simp only [atLimit,dite_eq_right h]
    cases he : s i with
    | none => rfl
    | some v => exact (h ⟨v,i,he⟩).elim

theorem atLimit_visible (proj : ∀ i j : Set.Iio δ, i ≤ j → project i (s j) = s i) :
    project δ (atLimit s) = atLimit s := by
  classical
  by_cases h : ∃ v, ∃ i, s i = some v
  · obtain ⟨i,hi⟩ := atLimit_spec s h
    exact project_of_visible i.property.le ((atLimit_project s proj i).trans hi)
  · simp only [atLimit,dite_eq_right h]; rfl

/-- A finite list of stamps visible at a limit is already visible at a single
earlier stage. The empty list uses stage zero. -/
theorem finite_visible {α : Type*} [Fintype α] (hd : Order.IsSuccLimit δ) (l : α → Stamp)
    (vis : ∀ x, project δ (l x) = l x) : ∃ η : Set.Iio δ, ∀ x, project η (l x) = l x := by
  classical
  let cutoff (s : Stamp) : Ordinal.{0} := s.elim 0 (fun v => Order.succ v.1)
  have hdpos : 0 < δ := bot_lt_iff_ne_bot.mpr hd.ne_bot
  have lt (x : α) : cutoff (l x) < δ := by
    rcases he : l x with _ | ⟨β,n⟩
    · exact hdpos
    · have v := vis x
      rw [he] at v
      exact hd.succ_lt (by simpa [project] using v)
  let η := Finset.univ.sup (fun x => cutoff (l x))
  have small : η < δ := (Finset.sup_lt_iff hdpos).mpr (fun x _ => lt x)
  refine ⟨⟨η,small⟩,fun x => ?_⟩
  have bound : cutoff (l x) ≤ η := Finset.le_sup (f := fun y => cutoff (l y)) (Finset.mem_univ x)
  rcases he : l x with _ | ⟨β,n⟩
  · rfl
  · rw [he] at bound
    have hb : β < η := (Order.lt_succ β).trans_le bound
    change project η _ = _
    simp [project,hb]

end VCSimpler.Stamp
