module

public import VCSimpler.Cover

/-! # A successor stamp is determined by its projection and offset -/

public section

namespace VCSimpler

namespace Stamp

theorem project_eq_none {ξ : Ordinal.{0}} {s : Stamp} : project ξ s = none ↔ Present ξ s := by
  rcases s with _ | ⟨a,n⟩ <;> simp [project, Present]

theorem project_eq_some {ξ a : Ordinal.{0}} {s : Stamp} {n : ℕ+} :
    project ξ s = some (a,n) ↔ a < ξ ∧ s = some (a,n) := by
  rcases s with _ | ⟨b,m⟩
  · simp [project]
  by_cases hb : b < ξ <;> simp [project, hb] <;> grind

theorem offset_at_successor {ξ : Ordinal.{0}} {s : Stamp}
    (hs : project (Order.succ ξ) s = s) (h : Present ξ s) :
    s = none ∨ ∃ n : ℕ+, s = some (ξ,n) := by
  rcases s with _ | ⟨a,n⟩
  · exact Or.inl rfl
  have ha := (project_eq_some.mp hs).1
  have he := le_antisymm (Order.lt_succ_iff.mp ha) h
  exact Or.inr ⟨n, by rw [he]⟩

theorem successor_ext {ξ : Ordinal.{0}} {s t : Stamp}
    (hs : project (Order.succ ξ) s = s) (ht : project (Order.succ ξ) t = t)
    (he : project ξ s = project ξ t) (hoff : Present ξ s → offset ξ s = offset ξ t) : s = t := by
  cases hv : project ξ s with
  | some v =>
    rcases v with ⟨a,n⟩
    exact (project_eq_some.mp hv).2.trans (project_eq_some.mp (he.symm.trans hv)).2.symm
  | none =>
    have h := hoff (project_eq_none.mp hv)
    rcases offset_at_successor hs (project_eq_none.mp hv) with rfl | ⟨n,rfl⟩ <;>
      rcases offset_at_successor ht (project_eq_none.mp (he.symm.trans hv)) with rfl | ⟨m,rfl⟩ <;>
      simp_all [offset]

end Stamp

end VCSimpler
