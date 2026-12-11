module

public import VCSimpler.ProjectReceiver
public import VCSimpler.ReceivingLimit
public import TauCeti.SetTheory.Cardinal.AlephOne

/-! # Each base receiver on a countable domain has a unique last stage -/

@[expose] public section

namespace VCSimpler.Reading

open Ordinal Cardinal Set

variable {M : Type*} [chartLanguage.Structure M]

theorem receiver_unique {ξ : Ordinal.{0}} {l k : M → Stamp}
    (hl : Receiver ξ l) (hk : Receiver ξ k) : l = k := by
  induction ξ using SuccOrder.limitRecOn generalizing l k with
  | isMin ζ hz =>
    have eq : ζ = 0 := hz.eq_bot
    subst ζ; funext x
    have none (s : Stamp) : s.project 0 = none := by
      rcases s with _ | ⟨β,n⟩ <;> simp [Stamp.project]
    exact (hl.1.visible x).symm.trans ((none _).trans ((none _).symm.trans (hk.1.visible x)))
  | succ ζ _ ih =>
    exact successor_unique hl hk (congrFun (ih (receiver_project hl (Order.le_succ ζ))
      (receiver_project hk (Order.le_succ ζ))))
  | isSuccLimit ζ hζ ih =>
    funext x
    obtain ⟨i,hi⟩ := Stamp.finite_visible hζ (fun b : Bool => if b then l x else k x)
      (fun b => by cases b <;> simp [hl.1.visible,hk.1.visible])
    have a : (l x).project i = l x := by simpa using hi true
    have b : (k x).project i = k x := by simpa using hi false
    exact a.symm.trans ((congrFun (ih i i.property (receiver_project hl i.property.le)
      (receiver_project hk i.property.le)) x).trans b)

def Reaches (M : Type*) [chartLanguage.Structure M] (ξ : Ordinal.{0}) := ∃ l : M → Stamp, Receiver ξ l

theorem Reaches.below {ξ η} (h : Reaches M ξ) (he : η ≤ ξ) : Reaches M η := by
  obtain ⟨l,hl⟩ := h
  exact ⟨_,receiver_project hl he⟩

theorem Reaches.limit {δ} (hd : Order.IsSuccLimit δ) (h : ∀ η < δ, Reaches M η) : Reaches M δ := by
  let tower (i : Set.Iio δ) := (h i i.property).choose
  have recv (i : Set.Iio δ) : Receiver i (tower i) := (h i i.property).choose_spec
  have coherent (i j : Set.Iio δ) (he : i ≤ j) := receiver_unique (receiver_project (recv j) he) (recv i)
  obtain ⟨l,⟨hl,_⟩,_⟩ := receiver_limit hd tower recv (fun i j he => congrFun (coherent i j he))
  exact ⟨l,hl⟩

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
