module

public import VCSimpler.StableGeneric
public import VCSimpler.UncountableGeneric

/-! # Witnesses at every finite grade and the exact process count -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Reading UncountableModel FirstOrder.Language Chart Coding

universe u

/-- Each finite grade gives a model of the same sentence. -/
structure Example (K : ℕ) where
  X : Model.{u}
  label : X.carrier → Stamp
  recv : Receiver first label
  generic : ExactAbove label ∅ (boundedClass first K)
  bound {n} {A : Chart (Fin n) first} {xs} : Occurs label A xs → A.topGrade ≤ K
  point (d : ℕ+) : d.val ≤ K → ∃ xs, Occurs label (topPoint first d) xs

theorem examples (K : ℕ) : Nonempty (Example.{u} K) := by
  let X := ULift.{u} first.ToType
  let e : Set.Iio first ≃ X := (Ordinal.ToType.mk (o := first)).toEquiv.trans Equiv.ulift.symm
  have : Infinite X := by
    by_contra! finite
    have cnt : (Set.Iio first).Countable := Set.countable_coe_iff.mp e.injective.countable
    exact TauCeti.not_countable_Ico_omega_one (omega_pos 1) (cnt.mono Set.Ico_subset_Iio_self)
  let U := Tower.complete e K
  let := U.structureOn
  have sat : SentenceInf.Realize sentence X := by
    have base := receiver_project U.receiver (show 0 ≤ first from bot_le)
    have zero : (fun x => (U.label x).project 0) = fun _ => none := by
      funext x
      rcases U.label x with _ | ⟨β,d⟩ <;> simp [Stamp.project]
    exact receiver_zero_iff.mp (zero ▸ base)
  refine ⟨⟨⟨X,U.structureOn,sat⟩,U.label,U.receiver,U.generic,fun h => U.bound h,?_⟩⟩
  intro d small
  have root : Occurs U.label (Generic.uniform first 0) Fin.elim0 :=
    ⟨names_empty U.lawful,fun i => Fin.elim0 i⟩
  have le : (topPoint first d).topGrade ≤ K := (topPoint_grade first d).trans_le small
  obtain ⟨ys,occ⟩ := U.one _ _ (topPoint first d)
    (Generic.empty_embeds _ (Fin.castAddEmb 1)) False.elim (ENat.natCast_le_natCast.mpr le) _ root
  exact ⟨_,occ⟩

namespace Example

variable {K J : ℕ} (s : Example.{u} K) (t : Example.{u} J)

theorem rank : AtProcess s.X :=
  le_antisymm ((process_le _).mpr (stable_generic s.recv s.generic))
    ((process_ge_iff s.X.base).mpr ⟨_,s.recv⟩)

theorem le_of_potential (h : PotentialIso (L := chartLanguage) s.X.carrier t.X.carrier) : K ≤ J := by
  by_cases zero : K = 0
  · exact zero ▸ Nat.zero_le _
  let d : ℕ+ := ⟨K,Nat.pos_of_ne_zero zero⟩
  obtain ⟨xs,occ⟩ := s.point d le_rfl
  have bf := (potentialIso_iff_bfEquiv_all.mp h) (Ordinal.lift.{u} first + 1)
  obtain ⟨_,forth,_⟩ := (BFEquiv.add_one _ _ _).mp bf
  obtain ⟨y,byx⟩ := forth (xs 0)
  have eq : Fin.snoc (Fin.elim0 : Fin 0 → s.X.carrier) (xs 0) = xs := by
    funext i; fin_cases i; rfl
  rw [eq] at byx
  have same := (BFEquiv.lift first _ _).mp byx
  exact (topPoint_grade first d).symm.trans_le (t.bound ((depth_iff s.recv t.recv occ).mp same))

theorem distinguish (h : PotentialIso (L := chartLanguage) s.X.carrier t.X.carrier) : K = J :=
  le_antisymm (s.le_of_potential t h) (t.le_of_potential s h.symm)

end Example

theorem infinite_process : Infinite (Classes AtProcess.{u}) := by
  let s (n : ℕ) := Classical.choice (examples.{u} n)
  let code (n : ℕ) : Classes AtProcess.{u} := ⟦⟨(s n).X,(s n).rank⟩⟧
  exact Infinite.of_injective code fun i j h => (s i).distinguish (s j) (Quotient.exact h)

/-- Exactly countably many potential-isomorphism classes have process rank ω₁. -/
theorem process_count : Cardinal.mk (Classes AtProcess.{u}) = Cardinal.aleph0 := by
  have := countable_process.{u}
  have := infinite_process.{u}
  exact Cardinal.mk_eq_aleph0 _

end VCSimpler.Scott
