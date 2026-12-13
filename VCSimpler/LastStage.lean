module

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

theorem Receiver.stage_embedding {ξ} {l : M → Stamp} (r : Receiver ξ l) : Nonempty (Set.Iio ξ ↪ M) := by
  have hit (i : Set.Iio ξ) : ∃ x, l x = some (i.val,1) := by
    obtain ⟨x,hx⟩ := successor_departs
      (receiver_project r (Order.succ_le_of_lt i.property)) 1
    exact ⟨x,Stamp.eq_of_project_some hx⟩
  choose pt stamp using hit
  have inj : Function.Injective pt := fun i j h => Subtype.ext
    (congrArg Prod.fst (Option.some.inj ((stamp i).symm.trans ((congrArg l h).trans (stamp j)))))
  exact ⟨⟨pt,inj⟩⟩

theorem misses_countable_stage [Countable M] : ∃ ξ < ω₁, ¬ Reaches M ξ := by
  by_contra! all
  obtain ⟨_,r⟩ := Reaches.limit (isSuccLimit_omega 1) all
  obtain ⟨e⟩ := r.stage_embedding
  exact TauCeti.not_countable_Ico_omega_one (omega_pos 1)
    ((countable_coe_iff.mp e.injective.countable).mono Ico_subset_Iio_self)

/-- A tower which stops below a given cut has a final receiver below that cut. -/
theorem Reaches.to_cut {δ : Ordinal.{0}} (base : Reaches M 0)
    (step : ∀ ξ < δ, Reaches M ξ → Reaches M (Order.succ ξ)) : Reaches M δ := by
  suffices go : ∀ ξ ≤ δ, Reaches M ξ from go _ le_rfl
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => exact fun _ => base
  | add_one α ih => exact fun le => step _ (Order.succ_le_iff.mp le) (ih (Order.succ_le_iff.mp le).le)
  | limit α hl ih => exact fun le => Reaches.limit hl (fun β lt => ih β lt (lt.le.trans le))

theorem exists_last_stage [Countable M] (base : Reaches M 0) :
    ∃ ρ < ω₁, Reaches M ρ ∧ ¬ Reaches M (Order.succ ρ) := by
  obtain ⟨ξ,hξ,miss⟩ := misses_countable_stage (M := M)
  by_contra! next
  exact miss (base.to_cut fun _ lt => next _ (lt.trans hξ))

end VCSimpler.Reading
