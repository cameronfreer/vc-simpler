module

public import VCSimpler.FO.GraphInternalRank
public import VCSimpler.FO.OrbitCardinal
public import VCSimpler.FO.SmallInduced
import TauCeti.ModelTheory.BackAndForth.Karp

/-! # Rigid spectra through the first uncountable internal rank

Each back-and-forth class of tuples is determined at some countable
depth. A set closed
under representatives of the one-point extensions at depth ω₁ therefore
induces a potentially isomorphic subgraph. Size ℵ₁ suffices for closure.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal Cardinal TauCeti

variable {V : Type} {G : SimpleGraph V}

/-- Closing under extension types at a stabilizing depth gives a
back-and-forth system between the induced graph and the whole graph. -/
theorem potential_induce {δ : Ordinal.{0}} (low : processRank G ≤ δ) (S : Set V)
    (closed : letI := model G
              ∀ n (b : Fin n → S) (x : V), ∃ y : S, BFEquiv (L := lang) δ (n+1)
                (Fin.snoc (Subtype.val ∘ b) x) (Fin.snoc (Subtype.val ∘ b) y.val)) :
    @PotentialIso lang S V (model (G.induce S)) (model G) := by
  let := model G
  let := model (G.induce S)
  have stable := (selfStabilizationOrdinal_le_iff (L := lang) V).mp low
  apply potentialIso_iff_exists_isTupleBFSystem.mpr
  let B := fun n (b : Fin n → S) (a : Fin n → V) =>
    BFEquiv (L := lang) δ n (Subtype.val ∘ b) a
  refine ⟨{p | B p.1 p.2.1 p.2.2}, ⟨?_,?_,?_,?_⟩⟩
  · change BFEquiv (L := lang) δ 0 (Subtype.val ∘ (Fin.elim0 : Fin 0 → S))
      (Fin.elim0 : Fin 0 → V)
    rw [Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → S)) (Fin.elim0 : Fin 0 → V)]
  · intro n b a h
    have same := (show BFEquiv (L := lang) δ n (Subtype.val ∘ b) a from h).sameAtomicType
    rw [sameAtomicType_iff]
    refine ⟨fun i j => Subtype.val_injective.eq_iff.symm.trans (same.eq_iff i j), ?_⟩
    rintro _ ⟨⟩ f
    exact same.rel_iff HubFormulas.adj f
  · intro n b a h x
    have step := stable.bfEquiv_of_bfEquiv (β := δ+1)
      (show BFEquiv (L := lang) δ n (Subtype.val ∘ b) a from h)
    obtain ⟨y,e⟩ := ((BFEquiv.add_one _ _ _).mp step).2.1 x.val
    refine ⟨y,?_⟩
    change B _ _ _
    simpa only [B, Fin.comp_snoc] using e
  · intro n b a h x
    have step := stable.bfEquiv_of_bfEquiv (β := δ+1)
      (show BFEquiv (L := lang) δ n (Subtype.val ∘ b) a from h)
    obtain ⟨y,e⟩ := ((BFEquiv.add_one _ _ _).mp step).2.2 x
    obtain ⟨z,f⟩ := closed n b y
    refine ⟨z,?_⟩
    change B _ _ _
    simpa only [B, Fin.comp_snoc] using f.symm.trans e

/-- Every set of at most ℵ₁ vertices is contained in an induced
submodel of size at most ℵ₁ in the same Scott class. -/
theorem small_induced_representative (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (low : graphInternalRank G ≤ ω₁) {A : Set V} (size : #A ≤ ℵ₁) :
    ∃ S : Set V, #S ≤ ℵ₁ ∧ A ⊆ S ∧ GraphClass Auxiliary.graphTheory G (G.induce S) := by
  let := model G
  obtain ⟨S, small, sub, closed⟩ := small_induced G (tuple_card_le_aleph_one G sat low) size
  let := model (G.induce S)
  have p := potential_induce ((processRank_le_internalRank G).trans low) S closed
  have h := potentialIso_iff_bfEquiv_all.mp p ω
  exact ⟨S, small, sub, h.elementarilyEquivalent.theory_model_iff.mpr sat, p⟩

/-- Through internal rank ω₁, every represented class has maximal
rigid spectrum at every uncountable size, even below the given model. -/
theorem maximal_rigid_of_internal_le_omega_one (Y : Type) [Uncountable Y]
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (low : graphInternalRank G ≤ ω₁) :
    #(RigidTypes Auxiliary.graphTheory G Y) = 2 ^ #Y := by
  obtain ⟨S, small, _, p⟩ := small_induced_representative sat low
    (A := ∅) (by simp)
  exact maximal_rigid_over_centers Auxiliary.theory Auxiliary.infinite G (G.induce S) p
    ((mk_subtype_le _).trans (small.trans (aleph_one_le_iff.mpr aleph0_lt_mk)))

end VCSimpler.FO.TriangleGraph.Wide
