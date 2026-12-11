module

public import VCSimpler.LastStage
public import VCSimpler.OnePoint
public import TauCeti.ModelTheory.Infinitary.Equiv

/-! # The last stage as an ordinal on TauCeti's model isomorphism classes -/

@[expose] public section

namespace VCSimpler.Reading

open FirstOrder FirstOrder.Language Coding Ordinal TauCeti TauCeti.RelationalConfiguration

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]

theorem receiver_transport (e : M ≃[chartLanguage] N) {ξ : Ordinal.{0}} {l : M → Stamp}
    (h : Receiver ξ l) : Receiver ξ (l ∘ e.symm) := by
  have := h.1.infinite
  refine ⟨⟨e.toEquiv.infinite_iff.mp inferInstance,(StrongHomClass.realize_sentenceInf e Coding.covers).mp h.1.covers,
    fun x => h.1.visible _,?_⟩,?_⟩
  · intro n d xs names β hb
    exact h.1.blocks d (e.symm ∘ xs) ((e.symm.map_rel d xs).mpr names) β hb
  · intro n a k D fits minimal xs names root
    obtain ⟨ys,hn,he⟩ := h.2 n a k D fits minimal (e.symm ∘ xs)
      ((e.symm.map_rel a xs).mpr names) root
    let zs := Fin.append (e.symm ∘ xs) ys
    have eq : e ∘ zs = Fin.append xs (e ∘ ys) := by
      funext i
      induction i using Fin.addCases <;> simp [zs,Function.comp_def]
    refine ⟨e ∘ ys,eq ▸ (e.map_rel D.base zs).mpr hn,fun i => ?_⟩
    rw [← eq]; simpa [zs,Function.comp_def] using he i

theorem reaches_iso (e : M ≃[chartLanguage] N) (ξ : Ordinal.{0}) : Reaches M ξ ↔ Reaches N ξ :=
  ⟨fun ⟨_,h⟩ => ⟨_,receiver_transport e h⟩, fun ⟨_,h⟩ => ⟨_,receiver_transport e.symm h⟩⟩

noncomputable abbrev BaseModel := modelsOf (V := ℕ) Coding.sentence
abbrev BaseType := Quotient (isoSetoidOn ℕ Coding.sentence)

def AtStage (c : BaseModel) (ξ : Ordinal.{0}) := @Reaches ℕ c.val.toStructure ξ

theorem base_last (c : BaseModel) : ∃ ρ < ω₁, AtStage c ρ ∧ ¬ AtStage c (Order.succ ρ) := by
  let := c.val.toStructure
  exact exists_last_stage (M := ℕ) ⟨_,receiver_zero_iff.mpr (mem_modelsOf.mp c.property)⟩

noncomputable def last (c : BaseModel) := (base_last c).choose

theorem last_spec (c : BaseModel) : last c < ω₁ ∧ AtStage c (last c) ∧ ¬ AtStage c (Order.succ (last c)) :=
  (base_last c).choose_spec

theorem atStage_iff (c : BaseModel) (ξ : Ordinal.{0}) : AtStage c ξ ↔ ξ ≤ last c := by
  let := c.val.toStructure
  obtain ⟨_,hr,hn⟩ := last_spec c
  exact ⟨fun h => le_of_not_gt (fun ht => hn (Reaches.below h (Order.succ_le_iff.mpr ht))),
    fun ht => Reaches.below hr ht⟩

noncomputable def height : BaseType → Ordinal.{0} :=
  Quotient.lift last (fun c d h => by
    obtain ⟨e⟩ := isoSetoid_apply.mp h
    have invariant := @reaches_iso ℕ ℕ c.val.toStructure d.val.toStructure e
    exact le_antisymm ((atStage_iff d _).mp ((invariant _).mp (last_spec c).2.1))
      ((atStage_iff c _).mp ((invariant _).mpr (last_spec d).2.1)))

theorem height_countable (q : BaseType) : height q < ω₁ := by
  induction q using Quotient.inductionOn with | _ c => exact (last_spec c).1

end VCSimpler.Reading
