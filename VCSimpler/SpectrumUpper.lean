module

public import VCSimpler.InternalCount

/-! # Counting chart structures and their isomorphism classes on a fixed carrier -/

@[expose] public section

namespace VCSimpler.Scott

open Cardinal FirstOrder TauCeti.RelationalConfiguration

variable {X : Type}

/-- A chart structure assigns one truth value to each relation symbol with a tuple
of arguments. Each finite arity contributes at most ℵ₁ such atoms. -/
theorem mk_chartStructure_le (hX : #X = ℵ₁) :
    #(chartLanguage.Structure X) ≤ 2 ^ ℵ₁ := by
  rw [← mk_congr (equivStructure (L := chartLanguage) (V := X)), mk_eq_two_power]
  apply power_le_power_left two_ne_zero
  rw [Atom, mk_sigma]
  calc
    _ ≤ sum (fun _ : ℕ => ℵ₁) := by
      apply sum_le_sum
      intro n
      simp only [mk_prod, mk_arrow, lift_id, hX]
      exact mul_le_of_le (aleph0_le_aleph 1) (mk_le_aleph0.trans (aleph0_le_aleph 1))
        (pow_le (aleph0_le_aleph 1) mk_lt_aleph0)
    _ = ℵ₁ := by rw [sum_const', mk_nat, aleph0_mul_aleph]

/-- Isomorphism restricted to the chart structures on `X` satisfying `P`. -/
def chartIsoSetoid (P : chartLanguage.Structure X → Prop) : Setoid (Subtype P) where
  r A B := Nonempty (@Language.Equiv chartLanguage X X A.val B.val)
  iseqv :=
    { refl A := ⟨@Language.Equiv.refl chartLanguage X A.val⟩
      symm {A B} := fun ⟨e⟩ => ⟨@Language.Equiv.symm chartLanguage X X A.val B.val e⟩
      trans {A B C} := fun ⟨e⟩ ⟨f⟩ =>
        ⟨@Language.Equiv.comp chartLanguage X X A.val B.val X C.val f e⟩ }

/-- Isomorphism classes of chart structures on the fixed carrier satisfying `P`. -/
abbrev IsoClasses (P : chartLanguage.Structure X → Prop) := Quotient (chartIsoSetoid P)

theorem mk_isoClasses_le (hX : #X = ℵ₁) (P : chartLanguage.Structure X → Prop) :
    #(IsoClasses P) ≤ 2 ^ ℵ₁ :=
  mk_quotient_le.trans ((mk_subtype_le P).trans (mk_chartStructure_le hX))

/-- A family indexed by subsets of `X` attains the upper bound if isomorphism
determines its index. The predicate need not be invariant under isomorphism. -/
theorem mk_isoClasses_eq (hX : #X = ℵ₁) (P : chartLanguage.Structure X → Prop)
    (F : Set X → chartLanguage.Structure X) (hF : ∀ s, P (F s))
    (separate : ∀ ⦃s t⦄, Nonempty (@Language.Equiv chartLanguage X X (F s) (F t)) → s = t) :
    #(IsoClasses P) = 2 ^ ℵ₁ := by
  apply le_antisymm (mk_isoClasses_le hX P)
  let code (s : Set X) : IsoClasses P := ⟦⟨F s, hF s⟩⟧
  have inj : Function.Injective code := fun _ _ h => separate (Quotient.exact h)
  simpa only [mk_set, hX] using mk_le_of_injective inj

end VCSimpler.Scott
