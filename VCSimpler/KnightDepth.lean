module

public import VCSimpler.Interlevel
public import VCSimpler.ModelHeight
public import VCSimpler.HeightSpectrum

/-! # Knight matches imply TauCeti back-and-forth equivalence

A match at stage ω·α certifies depth α. At a successor the last ω blocks
allow any finite donor to be made minimal above the preceding stage.
-/

public section

namespace VCSimpler.Reading

open TauCeti TauCeti.RelationalConfiguration Ordinal Coding

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]

theorem Match.depth (α : Ordinal.{0}) {l : M → Stamp} {k : N → Stamp}
    {n} {a : Fin n → M} {b : Fin n → N}
    (u : Receiver (ω*α) l) (v : Receiver (ω*α) k) (h : Match l k a b) :
    BFEquiv (L := chartLanguage) α n a b := by
  induction α using Ordinal.limitRecOn generalizing n l k with
  | zero => exact BFEquiv.zero.mpr (h.atomic u.1 v.1)
  | add_one α ih =>
    have eq : ω * (α+1) = ω*α + ω := Ordinal.mul_succ _ _
    have limit : Order.IsSuccLimit (ω * (α+1)) := eq ▸ isSuccLimit_add _ isSuccLimit_omega0
    have lt : ω*α < ω*(α+1) := by rw [eq]; exact lt_add_of_pos_right _ omega0_pos
    have u' := receiver_project u lt.le
    have v' := receiver_project v lt.le
    apply (BFEquiv.add_one α a b).mpr
    refine ⟨ih u' v' (h.project _),?_,?_⟩
    · intro x
      obtain ⟨y,hm⟩ := h.extend limit lt u v x
      exact ⟨y,ih u' v' hm⟩
    · intro y
      obtain ⟨x,hm⟩ := h.symm.extend limit lt v u y
      exact ⟨x,ih u' v' hm.symm⟩
  | limit α hl ih =>
    apply (BFEquiv.limit hl a b).mpr
    intro β hb
    have le : ω*β ≤ ω*α := by gcongr
    exact ih β hb (receiver_project u le) (receiver_project v le) (h.project _)

theorem high_matches (α : Ordinal.{0}) (c d : BaseModel)
    (hc : ω*α ≤ height ⟦c⟧) (hd : ω*α ≤ height ⟦d⟧) :
    bfEquivSetoid chartLanguage ℕ α c d := by
  obtain ⟨l,u⟩ := (atStage_iff c _).mpr hc
  obtain ⟨k,v⟩ := (atStage_iff d _).mpr hd
  apply bfEquivSetoid_apply.mpr
  apply @Match.depth ℕ ℕ c.val.toStructure d.val.toStructure α l k 0 Fin.elim0 Fin.elim0 u v
  exact ⟨0,Uniform.emptyChart,Fin.elim0,Fin.elim0,id,@names_empty ℕ c.val.toStructure _ _ u.1,@names_empty ℕ d.val.toStructure _ _ v.1,
    fun i => Fin.elim0 i,rfl,rfl⟩

theorem spectrum_of_terminal_counts
    (cofinal : ∀ β < ω₁, ∃ q : BaseType, β ≤ height q)
    (count : ∀ β < ω₁, (height ⁻¹' {β}).Countable) :
    countableModelCount (sentence ⊓ chartLanguage.infiniteSentence) = Cardinal.aleph 1 ∧
      ¬ HasPerfectlyManyCountableModels (sentence ⊓ chartLanguage.infiniteSentence) :=
  spectrum_of_heights height height_countable cofinal count (fun α ha =>
    ⟨ω*α,isPrincipal_mul_omega 1 omega0_lt_omega_one ha,high_matches α⟩)

end VCSimpler.Reading
