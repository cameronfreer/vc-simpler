module

public import VCSimpler.RankBridge

/-! # Scott classes of the finite-profile sentence -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal FirstOrder.Language Reading

universe u

variable {M : Type u} [chartLanguage.Structure M]

/-- Process rank is the supremum of tuple ranks, without adding one. -/
noncomputable abbrev processRank (M : Type u) [chartLanguage.Structure M] :=
  selfStabilizationOrdinal (L := chartLanguage) M

noncomputable abbrev internalRank (M : Type u) [chartLanguage.Structure M] :=
  internalScottRank (L := chartLanguage) M

theorem processRank_def : processRank M =
    ⨆ p : Σ n, Fin n → M, orbitRank (L := chartLanguage) p.2 :=
  selfStabilizationOrdinal_eq_iSup_orbitRank

theorem process_le (α : Ordinal.{0}) : processRank M ≤ Ordinal.lift.{u} α ↔
    SelfStabilizesCompletely (L := chartLanguage) M α := by
  rw [processRank,selfStabilizationOrdinal_le_iff,selfStabilizesCompletely_def,
    selfStabilizesCompletely_def,← lift_add_one]
  simp only [BFEquiv.lift]

theorem process_ge_iff (base : Reaches M 0) :
    Ordinal.lift.{u} (ω₁ : Ordinal.{0}) ≤ processRank M ↔ Reaches M ω₁ := by
  rw [reaches_iff_unstable base]
  constructor
  · intro ge α lt stable
    exact lt.not_ge (Ordinal.lift_le.mp (ge.trans ((process_le _).mpr stable)))
  · intro never
    by_contra! lt
    obtain ⟨α,ha,eq⟩ := Ordinal.lt_lift_iff.mp lt
    exact never _ ha ((process_le _).mp eq.ge)

theorem terminal_of_process (base : Reaches M 0)
    (r : processRank M = Ordinal.lift.{u} (ω₁ : Ordinal.{0})) :
    Reaches M ω₁ ∧ ¬ Reaches M (Order.succ ω₁) :=
  ⟨(process_ge_iff base).mp r.ge,fun h => successor_unstable h ((process_le _).mp r.le)⟩

/-- Models can have any carrier in the indicated universe. -/
structure Model where
  carrier : Type u
  str : chartLanguage.Structure carrier
  sat : @SentenceInf.Realize _ _ Coding.sentence carrier str

attribute [instance] Model.str

def AtProcess (X : Model.{u}) : Prop :=
  processRank X.carrier = Ordinal.lift.{u} (ω₁ : Ordinal.{0})

def AtInternal (α : Ordinal.{0}) (X : Model.{u}) : Prop :=
  internalRank X.carrier = Ordinal.lift.{u} α

def potential (P : Model.{u} → Prop) : Setoid (Subtype P) where
  r x y := PotentialIso (L := chartLanguage) x.val.carrier y.val.carrier
  iseqv := ⟨fun _ => (FirstOrder.Language.Equiv.refl _ _).potentialIso,
    fun h => h.symm,fun h k => h.trans k⟩

abbrev Classes (P : Model.{u} → Prop) := Quotient (potential P)

theorem Model.base (X : Model) : Reaches X.carrier 0 := ⟨_,receiver_zero_iff.mpr X.sat⟩

theorem countable_process : Countable (Classes AtProcess.{u}) := by
  classical
  let X (q : Classes AtProcess.{u}) := q.out.val
  have terminal (q : Classes AtProcess.{u}) := terminal_of_process (X q).base q.out.property
  let l (q) := (terminal q).1.choose
  have recv (q) : Receiver ω₁ (l q) := (terminal q).1.choose_spec
  have tk (q) := terminal_key (recv q) (terminal q).2
  let code (q) := tag (tk q).choose
  apply Function.Injective.countable (f := code)
  intro p q eq
  rw [← Quotient.out_eq p,← Quotient.out_eq q]
  exact Quotient.sound (potential_of_tag (recv p) (recv q) (tk p).choose_spec (tk q).choose_spec eq)

end VCSimpler.Scott
