module

public import VCSimpler.Cover

/-! # Uniqueness of a receiving successor on fixed points -/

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

namespace Reading

open Coding

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l l' : M → Stamp}

theorem successor_unique (u : Receiver (Order.succ ξ) l) (v : Receiver (Order.succ ξ) l')
    (proj : ∀ x, (l x).project ξ = (l' x).project ξ) : l = l' := by
  classical
  obtain ⟨a, ha⟩ := successor_departs u 1
  obtain ⟨b, hb⟩ := successor_departs v 1
  have pres (x : M) : (l x).Present ξ ↔ (l' x).Present ξ := by
    rw [← Stamp.project_eq_none, ← Stamp.project_eq_none, proj]
  funext y
  apply Stamp.successor_ext (u.1.visible _) (v.1.visible _) (proj y)
  intro hy
  apply ENat.eq_of_forall_natCast_le_iff
  intro t
  let d : ℕ+ := ⟨t+2, by omega⟩
  let : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨zs, named, hz⟩ := realizes_departing u (Order.lt_succ ξ) d 1
  let pts : Fin 4 → M := ![a,b,y,zs 0]
  obtain ⟨n, D, ys, f, hd, hpts⟩ := common_cover u.1 pts
  have fa : ys (f 0) = a := congrFun hpts 0
  have fb : ys (f 1) = b := congrFun hpts 1
  have fy : ys (f 2) = y := congrFun hpts 2
  have fz : ys (f 3) = zs 0 := congrFun hpts 3
  let B := startingMask (l ∘ ys) ξ
  have memB (i : Fin n) : i ∈ B ↔ (l (ys i)).Present ξ := by
    simp only [B, startingMask, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  have hB : startingMask (l' ∘ ys) ξ = B := by
    ext i
    rw [memB]
    simp only [startingMask, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, pres]
  have hn : Names (⟨Uniform.tables (Fin 1) d, Uniform.legal d⟩ : BaseChart 1)
      (fun _ => ys (f 3)) := by
    rw [fz]
    have he : (fun _ : Fin 1 => zs 0) = zs := funext fun i => congrArg zs (Fin.ext (by omega))
    rw [he]
    exact named
  have hH := singleton_grade_le hd d hn (B := B) (memB _ |>.mpr (by
    rw [fz, hz]; exact le_rfl))
  have dgt : 1 < D.val.grade B := (show 1 < d.val by dsimp [d]; omega).trans_le hH
  have hm : Names D ys := names_self hd
  have h₁ := u.1.blocks D ys hm ξ (Order.lt_succ ξ)
  have h₂ := v.1.blocks D ys hm ξ (Order.lt_succ ξ)
  rw [hB] at h₂
  have hl := D.val.low_forces_row h₁ ((memB _).mpr (by rw [fa, ha]; exact le_rfl))
    (by simpa [fa, ha, Stamp.offset] using dgt : (l (ys (f 0))).offset ξ < D.val.grade B)
  have hr := D.val.low_forces_row h₂ ((memB _).mpr ((pres _).mpr (by rw [fb,hb]; exact le_rfl)))
    (by simpa [fb, hb, Stamp.offset] using dgt : (l' (ys (f 1))).offset ξ < D.val.grade B)
  have hym := (memB (f 2)).mpr (fy ▸ hy)
  have eq := (hl _ hym).trans (hr _ hym).symm
  change min ((l (ys (f 2))).offset ξ) (D.val.grade B : ℕ∞) =
    min ((l' (ys (f 2))).offset ξ) (D.val.grade B : ℕ∞) at eq
  rw [fy] at eq
  have ht : (t : ℕ∞) ≤ D.val.grade B := by
    exact_mod_cast (show t ≤ d.val by dsimp [d]; omega).trans hH
  simpa only [le_min_iff, ht, and_true] using
    Iff.of_eq (congrArg (fun z : ℕ∞ => (t : ℕ∞) ≤ z) eq)

end Reading
end VCSimpler
