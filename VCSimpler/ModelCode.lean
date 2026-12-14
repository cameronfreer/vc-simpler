module

public import VCSimpler.Census

/-! # A complete height and record invariant on the actual quotient of countable models -/

@[expose] public section

namespace VCSimpler.Reading

open FirstOrder TauCeti TauCeti.RelationalConfiguration Ordinal

/-- A countable height and an admissible entry of the terminal table. -/
@[ext] structure ModelCode where
  stage : Ordinal.{0}
  small : stage < ω₁
  record : Tag
  valid : Admissible stage record

def AtRecord (c : BaseModel) (p : ModelCode) : Prop :=
  let := c.val.toStructure
  ∃ l : ℕ → Stamp, Receiver p.stage l ∧ Records p.stage l p.record

variable {c d : BaseModel} {p q : ModelCode}

theorem AtRecord.last_eq (h : AtRecord c p) : last c = p.stage := by
  let := c.val.toStructure
  obtain ⟨_,r,t⟩ := h
  exact le_antisymm
    (le_of_not_gt fun lt => t.terminal r ((atStage_iff c _).mpr (Order.succ_le_iff.mpr lt)))
    ((atStage_iff c _).mp ⟨_,r⟩)

theorem AtRecord.transfer (h : AtRecord c p) (e : isoSetoidOn ℕ Coding.sentence c d) :
    AtRecord d p := by
  obtain ⟨f⟩ := isoSetoid_apply.mp e
  obtain ⟨l,r,t⟩ := h
  have s := @receiver_transport ℕ ℕ c.val.toStructure d.val.toStructure f p.stage l r
  exact ⟨_,s,@Records.transfer ℕ ℕ c.val.toStructure d.val.toStructure _ _ _ _ r s
    ((@countable_potentialIso_iff_iso chartLanguage ℕ ℕ c.val.toStructure d.val.toStructure
      inferInstance inferInstance).mpr ⟨f⟩) t⟩

theorem AtRecord.unique (h : AtRecord c p) (g : AtRecord c q) : p = q := by
  have eq := h.last_eq.symm.trans g.last_eq
  rcases p with ⟨ξ,hξ,t,a⟩
  rcases q with ⟨η,hη,u,b⟩
  change ξ = η at eq
  subst η
  let := c.val.toStructure
  obtain ⟨l,r,f⟩ := h
  obtain ⟨k,s,z⟩ := g
  have same : l = k := receiver_unique r s
  subst k
  have tu : t = u := f.unique r z
  subst u
  rfl

theorem code_exists (c : BaseModel) : ∃ p, AtRecord c p := by
  let := c.val.toStructure
  obtain ⟨small,⟨l,r⟩,stop⟩ := last_spec c
  obtain ⟨t,h⟩ := terminal_record r stop
  exact ⟨⟨_,small,t,h.admissible r⟩,l,r,h⟩

theorem code_realized (p : ModelCode) : ∃ c, AtRecord c p := by
  obtain ⟨S,l,r,t⟩ := realize_record p.small p.valid
  let c := RelationalConfiguration.ofStructure chartLanguage ℕ
  have eq : c.toStructure = S := toStructure_ofStructure S
  have sat : c ∈ modelsOf Coding.sentence := by
    apply mem_modelsOf.mpr
    rw [eq]
    apply receiver_zero_iff.mp
    have z : (fun x => (l x).project 0) = fun _ => none := by
      funext x
      rcases l x with _ | ⟨β,d⟩ <;> simp [Stamp.project]
    exact z ▸ receiver_project r (show 0 ≤ p.stage from bot_le)
  refine ⟨⟨c,sat⟩,l,?_,?_⟩
  · change @Receiver ℕ c.toStructure _ _
    rw [eq]; exact r
  · change @Records ℕ c.toStructure _ _ _
    rw [eq]; exact t

noncomputable def code (a : BaseType) : ModelCode := (code_exists a.out).choose

theorem code_spec (c : BaseModel) : AtRecord c (code ⟦c⟧) :=
  (code_exists (Quotient.out (⟦c⟧ : BaseType))).choose_spec.transfer
    (Quotient.exact (Quotient.out_eq (⟦c⟧ : BaseType)))

theorem code_iff (c : BaseModel) (p : ModelCode) : code ⟦c⟧ = p ↔ AtRecord c p :=
  ⟨fun e => e ▸ code_spec c,fun h => (code_spec c).unique h⟩

theorem code_bijective : Function.Bijective code := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ c =>
    induction b using Quotient.inductionOn with | _ d =>
    intro eq
    obtain ⟨l,r,h⟩ := code_spec c
    obtain ⟨k,s,g⟩ := (code_iff d _).mp eq.symm
    apply Quotient.sound
    apply isoSetoid_apply.mpr
    exact (@iso_iff_record ℕ ℕ c.val.toStructure d.val.toStructure _ _ _ _ _
      inferInstance inferInstance r s h g).mpr rfl
  · intro p
    obtain ⟨c,h⟩ := code_realized p
    exact ⟨⟦c⟧,(code_iff c p).mpr h⟩

/-- The classification is on the isomorphism quotient used in the spectrum proof. -/
noncomputable def censusEquiv : BaseType ≃ ModelCode := Equiv.ofBijective code code_bijective

@[simp] theorem census_stage (a : BaseType) : (censusEquiv a).stage = height a := by
  induction a using Quotient.inductionOn with
  | _ c => exact (code_spec c).last_eq.symm

end VCSimpler.Reading
