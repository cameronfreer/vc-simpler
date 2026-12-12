module

public import VCSimpler.Exactness
public import VCSimpler.SuccessorTest
public import VCSimpler.ReceivingLimit
public import TauCeti.SetTheory.Cardinal.AlephOne

/-! # Each base receiver on a countable domain has a unique last stage -/

@[expose] public section

namespace VCSimpler.Reading

open Ordinal Cardinal Set

variable {M : Type*} [chartLanguage.Structure M]

def Reaches (M : Type*) [chartLanguage.Structure M] (ξ : Ordinal.{0}) := ∃ l : M → Stamp, Receiver ξ l

theorem Reaches.below {ξ η} (h : Reaches M ξ) (he : η ≤ ξ) : Reaches M η := by
  obtain ⟨l,hl⟩ := h
  exact ⟨_,receiver_project hl he⟩

/-- The hierarchy advances exactly when the finite values of the least
block on the remaining points are unbounded. In fact it then realizes
every positive integer. -/
theorem reaches_succ_iff {ξ} {l : M → Stamp} (u : Receiver ξ l) :
    Reaches M (Order.succ ξ) ↔
      ∀ n : ℕ, ∃ x, l x = none ∧ ↑n < Context.limiting ξ l x ∧ Context.limiting ξ l x < ⊤ := by
  constructor
  · rintro ⟨q,v⟩ n
    have proj := congrFun (receiver_unique (receiver_project v (Order.le_succ ξ)) u)
    obtain ⟨x,hx⟩ := successor_departs v ⟨n+1,Nat.succ_pos n⟩
    have old : l x = none := (proj x).symm.trans (Stamp.project_eq_none.mpr (by rw [hx]; exact le_rfl))
    refine ⟨x,old,?_⟩
    rw [← successor_offset v proj old,hx]
    simpa [Stamp.offset] using ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)
  · intro high
    have bound : Context.gradeBound ξ l = ⊤ := by
      cases eq : Context.gradeBound ξ l using ENat.recTopCoe with
      | top => rfl
      | coe k =>
        obtain ⟨x,hx,lt,_⟩ := high k
        apply (lt.not_ge (iSup_le fun C => ?_)).elim
        by_cases h : x ∈ Set.range C.point
        · obtain ⟨i,rfl⟩ := h
          rw [C.local_point u.1]
          exact (ENat.natCast_le_natCast.mpr (C.chart.tables.row_le_grade
            (mem_finalTop.mpr ((C.occurs.2 i).symm.trans hx)))).trans (C.grade_le_bound.trans_eq eq)
        · simp [Context.localOffset,h]
    obtain ⟨_,top,_,finite⟩ := high 0
    exact ⟨_,canonical_receives u bound top finite.ne⟩

theorem Reaches.limit {δ} (hd : Order.IsSuccLimit δ) (h : ∀ η < δ, Reaches M η) : Reaches M δ := by
  let tower (i : Set.Iio δ) := (h i i.property).choose
  have recv (i : Set.Iio δ) : Receiver i (tower i) := (h i i.property).choose_spec
  have coherent (i j : Set.Iio δ) (he : i ≤ j) := receiver_unique (receiver_project (recv j) he) (recv i)
  exact receiver_limit hd tower recv (fun i j he => congrFun (coherent i j he))

theorem misses_countable_stage [Countable M] : ∃ ξ < ω₁, ¬ Reaches M ξ := by
  classical
  by_contra! all
  let S := Ico 0 (ω₁ : Ordinal.{0})
  let upper (i : S) := (all (Order.succ i.val) ((isSuccLimit_omega 1).succ_lt i.property.2)).choose
  have recv (i : S) : Receiver (Order.succ i.val) (upper i) :=
    (all _ ((isSuccLimit_omega 1).succ_lt i.property.2)).choose_spec
  let pt (i : S) := (successor_departs (recv i) 1).choose
  have stamp (i : S) : upper i (pt i) = some (i.val,1) := (successor_departs (recv i) 1).choose_spec
  have distinct {i j : S} (lt : i < j) : pt i ≠ pt j := by
    intro eq
    have compatible := receiver_unique (receiver_project (recv j) (Order.succ_le_succ lt.le)) (recv i)
    have h := congrFun compatible (pt i)
    change (upper j (pt i)).project (Order.succ i.val) = upper i (pt i) at h
    rw [stamp i,eq,stamp j] at h
    exact lt.ne (Subtype.ext (congrArg Prod.fst (Option.some.inj (Stamp.eq_of_project_some h))).symm)
  have inject : Function.Injective pt := by
    intro i j eq
    rcases lt_trichotomy i j with lt | he | gt
    · exact (distinct lt eq).elim
    · exact he
    · exact (distinct gt eq.symm).elim
  have := inject.countable
  exact TauCeti.not_countable_Ico_omega_one (omega_pos 1) (countable_coe_iff.mp this)

theorem exists_last_stage [Countable M] (base : Reaches M 0) :
    ∃ ρ < ω₁, Reaches M ρ ∧ ¬ Reaches M (Order.succ ρ) := by
  obtain ⟨ξ,hξ,miss⟩ := misses_countable_stage (M := M)
  let S := {θ : Ordinal.{0} | θ < ω₁ ∧ ¬ Reaches M θ}
  obtain ⟨θ,ht,least⟩ := wellFounded_lt.has_min S ⟨ξ,hξ,miss⟩
  have earlier (ζ) (lt : ζ < θ) : Reaches M ζ := by
    by_contra hn
    exact least ζ ⟨lt.trans ht.1,hn⟩ lt
  induction θ using Order.isSuccLimitRecOn with
  | isMin ζ hz => exact (ht.2 (hz.eq_bot ▸ base)).elim
  | succ ζ _ => exact ⟨ζ,(Order.lt_succ ζ).trans ht.1,earlier ζ (Order.lt_succ ζ),ht.2⟩
  | isSuccLimit ζ hζ => exact (ht.2 (Reaches.limit hζ earlier)).elim

end VCSimpler.Reading
