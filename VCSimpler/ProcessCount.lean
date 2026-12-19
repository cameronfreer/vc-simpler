module

public import VCSimpler.StableGeneric
public import VCSimpler.UncountableGeneric

/-! # Witnesses at every bound and the exact process count -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Reading UncountableModel FirstOrder.Language Chart Coding

universe u

open Reading.Context

theorem processCode_eq {X : Model.{u}} (h : AtProcess X) {l : X.carrier → Stamp}
    (r : Receiver first l) :
    processCode (⟦⟨X,h⟩⟧ : Classes AtProcess) = gradeBound first l := by
  let q : Classes AtProcess := ⟦⟨X,h⟩⟧
  have s := ((process_ge_iff q.out.val.base).mp q.out.property.ge).choose_spec
  have same : PotentialIso (L := chartLanguage) q.out.val.carrier X.carrier :=
    Quotient.exact (Quotient.out_eq q)
  exact le_antisymm ((levelLE_iff s r).mp (.of_potential same _))
    ((levelLE_iff r s).mp (.of_potential same.symm _))

/-- Each bound, including infinity, has a representative on a copy of ω₁. -/
structure Sample (ξ : Ordinal.{0}) (K : ℕ∞) where
  X : Model.{u}
  label : X.carrier → Stamp
  recv : Receiver ξ label
  generic : ExactAbove label ∅ (boundedClass ξ K)
  grade : gradeBound ξ label = K

/-- Any complete directed family gives a sample with the prescribed grade bound. -/
noncomputable def sampleAtHeight {w : Height} {X : Type u} [Infinite X] {K : ℕ∞}
    {S : Set (Node w X K)} (U : Complete S) : Sample.{u} w.ξ K := by
  let := U.structureOn
  have sat : SentenceInf.Realize sentence X := by
    have base := receiver_project U.receiver (show 0 ≤ w.ξ from bot_le)
    have zero : (fun x => (U.label x).project 0) = fun _ => none := by
      funext x
      rcases U.label x with _ | ⟨β,d⟩ <;> simp [Stamp.project]
    exact receiver_zero_iff.mp (zero ▸ base)
  refine ⟨⟨X,U.structureOn,sat⟩,U.label,U.receiver,U.generic,?_⟩
  change gradeBound w.ξ U.label = K
  apply le_antisymm (iSup_le fun C => U.bound C.occurs)
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  by_cases h : n = 0
  · simp [h]
  let d : ℕ+ := ⟨n,Nat.pos_of_ne_zero h⟩
  have small : ↑(topPoint w.ξ d).topGrade ≤ K := by rw [topPoint_grade]; exact hn
  have root : Occurs U.label (Generic.uniform w.ξ 0) Fin.elim0 :=
    ⟨names_empty U.lawful,fun i => Fin.elim0 i⟩
  obtain ⟨_,occ⟩ := U.one _ _ (topPoint w.ξ d)
    (Generic.empty_embeds _ (Fin.castAddEmb 1)) False.elim small _ root
  have bound := occ.bound
  rw [topPoint_grade] at bound
  exact bound

noncomputable abbrev sampleOfComplete {w : Stage} {X : Type u} [Infinite X] {K : ℕ∞}
    {S : Set (Node w X K)} (U : Complete S) : Sample.{u} w.ξ K :=
  sampleAtHeight U

theorem samples (w : Stage) (K : ℕ∞) : Nonempty (Sample.{u} w.ξ K) := by
  let X := ULift.{u} first.ToType
  let e : Set.Iio first ≃ X := (Ordinal.ToType.mk (o := first)).toEquiv.trans Equiv.ulift.symm
  have : Infinite X := by
    by_contra! finite
    have cnt : (Set.Iio first).Countable := Set.countable_coe_iff.mp e.injective.countable
    exact TauCeti.not_countable_Ico_omega_one (omega_pos 1) (cnt.mono Set.Ico_subset_Iio_self)
  exact ⟨sampleOfComplete (Tower.complete w e K)⟩

abbrev Example (K : ℕ∞) := Sample.{u} first K

theorem examples (K : ℕ∞) : Nonempty (Example.{u} K) :=
  samples ⟨first,omega_pos 1,omega_lt_omega.mpr one_lt_two⟩ K

theorem Example.rank {K} (s : Example.{u} K) : AtProcess s.X :=
  (rank_at_limit (Cardinal.isSuccLimit_omega 1) s.recv).mpr (s.grade.symm ▸ s.generic)

theorem processCode_surjective : Function.Surjective processCode.{u} := by
  intro K
  obtain ⟨s⟩ := examples.{u} K
  exact ⟨⟦⟨s.X,s.rank⟩⟧,(processCode_eq s.rank s.recv).trans s.grade⟩

/-- Classification of all processes of rank ω₁ by the bound at level ω₁. -/
noncomputable def processEquiv : Classes AtProcess.{u} ≃ ℕ∞ :=
  Equiv.ofBijective processCode ⟨processCode_injective, processCode_surjective⟩

theorem infinite_process : Infinite (Classes AtProcess.{u}) :=
  Infinite.of_injective (fun n : ℕ => processEquiv.symm (n : ℕ∞))
    (fun _ _ h => ENat.natCast_inj.mp (processEquiv.symm.injective h))

/-- Exactly countably many potential-isomorphism classes have process rank ω₁. -/
theorem process_count : Cardinal.mk (Classes AtProcess.{u}) = Cardinal.aleph0 := by
  have := countable_process.{u}
  have := infinite_process.{u}
  exact Cardinal.mk_eq_aleph0 _

end VCSimpler.Scott
