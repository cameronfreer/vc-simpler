module

public import VCSimpler.FO.TriangleThinness
public import TauCeti.ModelTheory.BackAndForth.ExtensionSpectrum
public import TauCeti.ModelTheory.Scott.Stabilization
import TauCeti.ModelTheory.BackAndForth.Karp
import Mathlib.ModelTheory.Skolem

/-! # Excluding finite process ranks for the graph theory

A finite relational language has only finitely many back-and-forth classes
at each finite depth and fixed arity. In a model of the graph theory, the
interpreted thresholds already give infinitely many distinct unary types.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language Ordinal TauCeti

universe u v w

section FiniteLanguage

variable {L : Language.{u,v}} [L.IsRelational]

/-- At each finite depth there are finitely many classes, even when
comparing tuples across an entire family of structures. -/
theorem finite_bfTupleSetoid (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {ι : Type*} (M : ι → Type w)
    [∀ i, L.Structure (M i)] (d n : ℕ) :
    Finite (Quotient (bfTupleSetoid L M (d : Ordinal.{w}) n)) := by
  induction d generalizing n with
  | zero =>
    rw [Nat.cast_zero]
    let code (q : Quotient (bfTupleSetoid L M (0 : Ordinal.{w}) n)) : Set (AtomicIdx L n) :=
      {t | t.Holds q.out.2}
    apply Finite.of_injective code
    intro p q h
    rw [← Quotient.out_eq p, ← Quotient.out_eq q]
    exact Quotient.sound (bfTupleSetoid_apply.mpr
      (BFEquiv.zero.mpr ⟨Set.ext_iff.mp h⟩))
  | succ d ih =>
    rw [Nat.cast_succ]
    have := ih n
    have := ih (n + 1)
    obtain ⟨f, hf⟩ := exists_injective_quotient_bfTupleSetoid_add_one L M (d : Ordinal.{w}) n
    exact Finite.of_injective f hf

variable {M : Type w} [L.Structure M] {n : ℕ}

/-- At a stabilizing level, back-and-forth equivalence preserves every
first-order formula, regardless of its quantifier rank. -/
theorem realize_iff_of_stable {α : Ordinal.{w}}
    (stable : SelfStabilizesCompletely (L := L) M α)
    {a b : Fin n → M} (h : BFEquiv (L := L) α n a b) (φ : L.Formula (Fin n)) :
    φ.Realize a ↔ φ.Realize b := by
  let ψ : L.BoundedFormulaInf (ULift.{w} ℕ) Empty n :=
    (BoundedFormula.relabel Sum.inr φ).toInf
  have eq := (stable.bfEquiv_of_bfEquiv (β := ψ.qrank) h).realize_iff_of_qrank_le
    ψ le_rfl default default
  simpa only [ψ, BoundedFormula.realize_toInf, Formula.realize_relabel_sumInr] using eq

/-- A sequence of tuples distinguished by parameter-free formulas
precludes stabilization at any finite depth in a finite relational language. -/
theorem omega_le_of_separating_formulas [Finite (Σ k, L.Relations k)]
    (a : ℕ → Fin n → M) (φ : ℕ → L.Formula (Fin n))
    (sep : ∀ i j, (φ i).Realize (a j) ↔ j = i) :
    ω ≤ selfStabilizationOrdinal (L := L) M := by
  by_contra! lt
  obtain ⟨d, hd⟩ := Ordinal.lt_omega0.mp lt
  have stable := (selfStabilizationOrdinal_le_iff (L := L) (M := M)).mp hd.le
  let S := bfTupleSetoid L (fun _ : Unit => M) (d : Ordinal.{w}) n
  have : Finite (Quotient S) := finite_bfTupleSetoid L (fun _ : Unit => M) d n
  apply not_injective_infinite_finite (fun i => Quotient.mk S ⟨(), a i⟩)
  intro i j h
  have same : BFEquiv (L := L) (d : Ordinal.{w}) n (a i) (a j) :=
    bfTupleSetoid_apply.mp (Quotient.exact h)
  exact (sep j i).mp ((realize_iff_of_stable stable same (φ j)).mpr ((sep j j).mpr rfl))

end FiniteLanguage

open HubFormulas

/-- The unary graph tests interpreting the threshold predicates. -/
noncomputable def thresholdFormula (i : ℕ) : lang.Formula (Fin 1) :=
  T2.literal (Auxiliary.thresholdSymbol i) true

private theorem thresholds_small (M : Type) [str : lang.Structure M]
    (sat : M ⊨ Auxiliary.graphTheory) :
    ∃ a : ℕ → Fin 1 → M, ∀ i j, (thresholdFormula i).Realize (a j) ↔ j = i := by
  obtain ⟨G, eq, decoded, _⟩ := models_are_graphs Auxiliary.theory M sat
  subst str
  let := T2.decode Auxiliary.lang G
  let o := ((Auxiliary.model_iff _).mp decoded).order
  refine ⟨fun j => Subtype.val ∘ ![o.value j], fun i j => ?_⟩
  exact (o.threshold_iff i (o.value j)).trans o.value_injective.eq_iff

/-- Every model realizes infinitely many distinct unary types. The
thresholds in a small elementary submodel suffice in any universe. -/
theorem graphTheory_unary_types {M : Type*} [lang.Structure M] (sat : M ⊨ Auxiliary.graphTheory) :
    ∃ a : ℕ → Fin 1 → M, ∀ i j, (thresholdFormula i).Realize (a j) ↔ j = i := by
  obtain ⟨U, small⟩ := exists_small_elementarySubstructure lang M
  let e := equivShrink.{0} U
  let : lang.Structure (Shrink.{0} U) := e.inducedStructure
  let f : Shrink.{0} U ↪ₑ[lang] M := U.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding
  obtain ⟨a, sep⟩ := thresholds_small _ ((f.theory_model_iff _).mpr sat)
  exact ⟨fun j => f ∘ a j, fun i j => (f.map_formula _ _).trans (sep i j)⟩

/-- No adjacency structure satisfying the graph theory has finite process rank. -/
theorem omega_le_graphTheory_rank {M : Type*} [lang.Structure M] (sat : M ⊨ Auxiliary.graphTheory) :
    ω ≤ selfStabilizationOrdinal (L := lang) M := by
  have : Subsingleton (Σ k, lang.Relations k) := by
    constructor
    rintro ⟨_, r⟩ ⟨_, s⟩
    cases r
    cases s
    rfl
  obtain ⟨a, sep⟩ := graphTheory_unary_types sat
  exact omega_le_of_separating_formulas a thresholdFormula sep

/-- The least depth of simultaneous stabilization for all tuples of vertices. -/
noncomputable abbrev processRank {V : Type*} (G : SimpleGraph V) :=
  letI := model G
  selfStabilizationOrdinal (L := lang) V

theorem omega_le_processRank {V : Type*} (G : SimpleGraph V)
    (sat : letI := model G; V ⊨ Auxiliary.graphTheory) : ω ≤ processRank G := by
  let := model G
  exact omega_le_graphTheory_rank sat

end VCSimpler.FO.TriangleGraph.Wide
