module

public import VCSimpler.RankBridge
public import VCSimpler.Age

/-! # Scott classes of the finite-profile sentence -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal FirstOrder.Language Reading Reading.Context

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

theorem rank_ge_cut_iff {δ : Ordinal.{0}} (closed : ∀ α < δ, α + ω < δ)
    (base : Reaches M 0) : Ordinal.lift.{u} δ ≤ processRank M ↔ Reaches M δ := by
  rw [reaches_cut_iff closed base]
  constructor
  · intro ge α lt stable
    exact lt.not_ge (Ordinal.lift_le.mp (ge.trans ((process_le _).mpr stable)))
  · intro never
    by_contra! lt
    obtain ⟨α,ha,eq⟩ := Ordinal.lt_lift_iff.mp lt
    exact never _ ha ((process_le _).mp eq.ge)

theorem process_ge_iff (base : Reaches M 0) :
    Ordinal.lift.{u} (ω₁ : Ordinal.{0}) ≤ processRank M ↔ Reaches M ω₁ :=
  rank_ge_cut_iff (fun _ lt => isPrincipal_add_omega 1 lt omega0_lt_omega_one) base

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

/-- A process of rank ω₁ is generic for its actual bound. -/
theorem generic_of_process {X : Model.{u}} (r : AtProcess X) {l : X.carrier → Stamp}
    (u : Receiver ω₁ l) : ExactAbove l ∅ (boundedClass ω₁ (gradeBound ω₁ l)) :=
  u.generic_of_stable ((process_le _).mp r.le)

/-- The one invariant read from a representative, with no choices of determining roots. -/
noncomputable def processCode (q : Classes AtProcess.{u}) : ℕ∞ :=
  gradeBound ω₁ ((process_ge_iff q.out.val.base).mp q.out.property.ge).choose

theorem processCode_injective : Function.Injective processCode.{u} := by
  intro a b eq
  have ha := ((process_ge_iff a.out.val.base).mp a.out.property.ge).choose_spec
  have hb := ((process_ge_iff b.out.val.base).mp b.out.property.ge).choose_spec
  have ga : ExactAbove _ ∅ (boundedClass ω₁ (processCode a)) := generic_of_process a.out.property ha
  have gb : ExactAbove _ ∅ (boundedClass ω₁ (processCode b)) := generic_of_process b.out.property hb
  rw [eq] at ga
  rw [← Quotient.out_eq a,← Quotient.out_eq b]
  exact Quotient.sound (potential_of_exact_empty ha.1 hb.1 ga gb)

theorem countable_process : Countable (Classes AtProcess.{u}) :=
  processCode_injective.countable

end VCSimpler.Scott
