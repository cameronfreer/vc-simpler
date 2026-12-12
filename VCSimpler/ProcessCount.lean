module

public import VCSimpler.StableGeneric
public import VCSimpler.UncountableGeneric

/-! # Witnesses at every finite grade and the exact process count -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Reading UncountableModel FirstOrder.Language Chart Coding

universe u

open Reading.Context

/-- Potential isomorphism preserves every stage bound. A closed singleton
is enough to witness a strict inequality. -/
theorem bound_le_of_potential {M N : Type u} [chartLanguage.Structure M] [chartLanguage.Structure N]
    {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp} (r : Receiver ξ l) (s : Receiver ξ k)
    (h : PotentialIso (L := chartLanguage) M N) : gradeBound ξ l ≤ gradeBound ξ k := by
  apply iSup_le
  intro C
  by_cases zero : C.topGrade = 0
  · simp [zero]
  let d : ℕ+ := ⟨C.topGrade,Nat.pos_of_ne_zero zero⟩
  obtain ⟨xs,occ⟩ := r.has_point d C.grade_le_bound
  have bf := potentialIso_iff_bfEquiv_all.mp h (Ordinal.lift.{u} ξ + 1)
  obtain ⟨_,forth,_⟩ := (BFEquiv.add_one _ _ _).mp bf
  obtain ⟨y,byx⟩ := forth (xs 0)
  have eq : Fin.snoc (Fin.elim0 : Fin 0 → M) (xs 0) = xs := by
    funext i; fin_cases i; rfl
  rw [eq] at byx
  have dst := (depth_iff r s occ).mp ((BFEquiv.lift ξ _ _).mp byx)
  exact (ENat.natCast_le_natCast.mpr (topPoint_grade ξ d).ge).trans dst.bound

theorem processCode_eq {X : Model.{u}} (h : AtProcess X) {l : X.carrier → Stamp}
    (r : Receiver first l) :
    processCode (⟦⟨X,h⟩⟧ : Classes AtProcess) = gradeBound first l := by
  let q : Classes AtProcess := ⟦⟨X,h⟩⟧
  have s := ((process_ge_iff q.out.val.base).mp q.out.property.ge).choose_spec
  have same : PotentialIso (L := chartLanguage) q.out.val.carrier X.carrier :=
    Quotient.exact (Quotient.out_eq q)
  exact le_antisymm (bound_le_of_potential s r same) (bound_le_of_potential r s same.symm)

/-- Each bound, including infinity, has a representative on a copy of ω₁. -/
structure Example (K : ℕ∞) where
  X : Model.{u}
  label : X.carrier → Stamp
  recv : Receiver first label
  generic : ExactAbove label ∅ (boundedClass first K)
  grade : gradeBound first label = K

theorem examples (K : ℕ∞) : Nonempty (Example.{u} K) := by
  let X := ULift.{u} first.ToType
  let e : Set.Iio first ≃ X := (Ordinal.ToType.mk (o := first)).toEquiv.trans Equiv.ulift.symm
  have : Infinite X := by
    by_contra! finite
    have cnt : (Set.Iio first).Countable := Set.countable_coe_iff.mp e.injective.countable
    exact TauCeti.not_countable_Ico_omega_one (omega_pos 1) (cnt.mono Set.Ico_subset_Iio_self)
  let U := Tower.complete e K
  let := U.structureOn
  have sat : SentenceInf.Realize sentence X := by
    have base := receiver_project U.receiver (show 0 ≤ first from bot_le)
    have zero : (fun x => (U.label x).project 0) = fun _ => none := by
      funext x
      rcases U.label x with _ | ⟨β,d⟩ <;> simp [Stamp.project]
    exact receiver_zero_iff.mp (zero ▸ base)
  refine ⟨⟨⟨X,U.structureOn,sat⟩,U.label,U.receiver,U.generic,?_⟩⟩
  change gradeBound first U.label = K
  apply le_antisymm (iSup_le fun C => U.bound C.occurs)
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  by_cases h : n = 0
  · simp [h]
  let d : ℕ+ := ⟨n,Nat.pos_of_ne_zero h⟩
  have small : ↑(topPoint first d).topGrade ≤ K := by rw [topPoint_grade]; exact hn
  have root : Occurs U.label (Generic.uniform first 0) Fin.elim0 :=
    ⟨names_empty U.lawful,fun i => Fin.elim0 i⟩
  obtain ⟨_,occ⟩ := U.one _ _ (topPoint first d)
    (Generic.empty_embeds _ (Fin.castAddEmb 1)) False.elim small _ root
  have bound := occ.bound
  rw [topPoint_grade] at bound
  exact bound

theorem Example.rank {K} (s : Example.{u} K) : AtProcess s.X :=
  le_antisymm ((process_le _).mpr (stable_generic s.recv s.generic))
    ((process_ge_iff s.X.base).mpr ⟨_,s.recv⟩)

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
