module

public import VCSimpler.Interlevel
public import VCSimpler.ModelHeight
public import VCSimpler.GenericReceiver
public import TauCeti.ModelTheory.Counting.Scattered.Thin

/-! # Knight matches imply TauCeti back-and-forth equivalence

One late offset in a successor chart pays for one back-and-forth move.
-/

public section

namespace VCSimpler.Reading

open TauCeti TauCeti.RelationalConfiguration Ordinal Coding

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]

theorem Match.depth (α : Ordinal.{0}) {l : M → Stamp} {k : N → Stamp}
    {n} {a : Fin n → M} {b : Fin n → N}
    (u : Receiver α l) (v : Receiver α k) (h : Match l k a b) :
    BFEquiv (L := chartLanguage) α n a b := by
  induction α using Ordinal.limitRecOn generalizing n l k with
  | zero => exact BFEquiv.zero.mpr (h.atomic u.1 v.1)
  | add_one α ih =>
    have u' := receiver_project u (Order.le_succ α)
    have v' := receiver_project v (Order.le_succ α)
    apply (BFEquiv.add_one α a b).mpr
    refine ⟨ih u' v' (h.project _),?_,?_⟩
    · intro x
      obtain ⟨y,hm⟩ := h.extend u v x
      exact ⟨y,ih u' v' hm⟩
    · intro y
      obtain ⟨x,hm⟩ := h.symm.extend v u y
      exact ⟨x,ih u' v' hm.symm⟩
  | limit α hl ih =>
    apply (BFEquiv.limit hl a b).mpr
    intro β hb
    have le := hb.le
    exact ih β hb (receiver_project u le) (receiver_project v le) (h.project _)

theorem high_matches (α : Ordinal.{0}) (c d : BaseModel)
    (hc : α ≤ height ⟦c⟧) (hd : α ≤ height ⟦d⟧) :
    bfEquivSetoid chartLanguage ℕ α c d := by
  obtain ⟨l,u⟩ := (atStage_iff c _).mpr hc
  obtain ⟨k,v⟩ := (atStage_iff d _).mpr hd
  apply bfEquivSetoid_apply.mpr
  apply @Match.depth ℕ ℕ c.val.toStructure d.val.toStructure α l k 0 Fin.elim0 Fin.elim0 u v
  exact ⟨0,Uniform.emptyChart,Fin.elim0,Fin.elim0,id,@names_empty ℕ c.val.toStructure _ _ u.1,@names_empty ℕ d.val.toStructure _ _ v.1,
    fun i => Fin.elim0 i,rfl,rfl⟩

open Cardinal Set

/-- At each depth there is just one possible late type. The other types
are indexed by the models that have already stopped. -/
theorem thin_of_countable_fibers (terminal : ∀ β < ω₁, (height ⁻¹' {β}).Countable) :
    ¬ (isoSetoid chartLanguage ℕ).HasPerfectAntichainOn (modelsOf sentence) := by
  classical
  apply Setoid.isThinOn_iff.mp
  apply BFScattered.isThinOn
  apply bfScattered_iff.mpr
  intro α hα
  let Early := {q : BaseType // height q < α}
  have : Countable Early := (countable_preimage_Iio_of_lt_omega_one hα
    (fun o ho => terminal o (ho.trans hα))).to_subtype
  let obs (c : BaseModel) : Option Early :=
    if hx : height ⟦c⟧ < α then some ⟨⟦c⟧, hx⟩ else none
  have same (c d : BaseModel) (he : obs c = obs d) : bfEquivSetoid chartLanguage ℕ α c d := by
    by_cases hc : height ⟦c⟧ < α <;> by_cases hd : height ⟦d⟧ < α
    · have eq : (⟦c⟧ : BaseType) = ⟦d⟧ := by
        simp only [obs, dite_eq_left hc, dite_eq_left hd] at he
        exact congrArg Subtype.val (Option.some.inj he)
      exact isoSetoid_le_bfEquivSetoid α (Quotient.exact eq : isoSetoidOn ℕ Coding.sentence c d)
    · simp [obs, hc, hd] at he
    · simp [obs, hc, hd] at he
    · exact high_matches α c d (le_of_not_gt hc) (le_of_not_gt hd)
  let qmap (i : range obs) := Quotient.mk ((bfEquivSetoid chartLanguage ℕ α).comap Subtype.val)
    i.property.choose
  apply Function.Surjective.countable (f := qmap)
  intro q
  induction q using Quotient.inductionOn with
  | _ c =>
    let i : range obs := ⟨obs c, c, rfl⟩
    exact ⟨i, Quotient.sound (same _ _ i.property.choose_spec)⟩

end VCSimpler.Reading

namespace VCSimpler
open TauCeti TauCeti.RelationalConfiguration Reading Set Ordinal Cardinal

theorem spectrum_of_countable_fibers (fibers : ∀ β < ω₁, (height ⁻¹' {β}).Countable) :
    countableModelCount Coding.sentence = ℵ₁ ∧ ¬ HasPerfectlyManyCountableModels Coding.sentence := by
  classical
  apply not_hasVaughtDichotomy_iff.mp
  intro dichotomy
  rcases hasVaughtDichotomy_iff.mp dichotomy with small | perfect
  · have : Countable BaseType := (countableModelCount_le_aleph0_iff.mp small).1
    obtain ⟨β,hβ,bound⟩ := (countable_univ (α := BaseType)).exists_lt_omega_one_forall_lt
      (fun q _ => height_countable q)
    obtain ⟨q,hq⟩ := height_cofinal β hβ
    exact (bound q trivial).not_ge hq
  · obtain nat | ⟨n,finite⟩ := hasPerfectlyManyCountableModels_iff.mp perfect
    · exact thin_of_countable_fibers fibers nat
    · obtain ⟨P,_,nonempty,subset,_⟩ := Setoid.hasPerfectAntichainOn_iff.mp finite
      obtain ⟨c,hc⟩ := nonempty
      let := c.toStructure
      have hinf := (Coding.realize_sentence.mp (mem_modelsOf.mp (subset hc))).1.1
      exact _root_.not_finite (Fin n)

end VCSimpler
