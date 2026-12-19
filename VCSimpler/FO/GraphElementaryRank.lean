module

public import VCSimpler.FO.PrimeRank
import TauCeti.ModelTheory.Scott.AtomicDiagram
import TauCeti.ModelTheory.BackAndForth.Karp

/-! # First-order types and back-and-forth at ω

At a finite depth, each extension clause of a Scott formula needs only
one witness per realized extension type. In a finite relational language
this gives a first-order formula even for tuples in infinite structures.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language Ordinal TauCeti

private theorem finite_bf_diagram {L : Language} [L.IsRelational] [Finite (Σ k, L.Relations k)]
    {M : Type} [L.Structure M] (d : ℕ) {n : ℕ} (a : Fin n → M) :
    ∃ φ : L.BoundedFormula Empty n, ∀ {N : Type} [L.Structure N] (v : Empty → N) (b : Fin n → N),
      φ.Realize v b ↔ BFEquiv (L := L) (d : Ordinal.{0}) n a b := by
  induction d generalizing n with
  | zero =>
    refine ⟨firstOrderAtomicDiagram a, fun {N} _ v b => ?_⟩
    rw [Nat.cast_zero, BFEquiv.zero, realize_firstOrderAtomicDiagram_iff_sameAtomicType]
  | succ d ih =>
    let S := bfTupleSetoid L (fun _ : Unit => M) (d : Ordinal.{0}) (n + 1)
    have : Finite (Quotient S) := finite_bfTupleSetoid L (fun _ : Unit => M) d (n + 1)
    let cls (x : M) := Quotient.mk S ⟨(), Fin.snoc a x⟩
    choose rep hrep using fun q : Set.range cls => Set.mem_range.mp q.property
    let index (x : M) : Set.range cls := ⟨cls x, Set.mem_range_self x⟩
    have same (x : M) : BFEquiv (L := L) (d : Ordinal.{0}) (n + 1)
        (Fin.snoc a x) (Fin.snoc a (rep (index x))) :=
      bfTupleSetoid_apply.mp (Quotient.exact (hrep (index x)).symm)
    obtain ⟨φ, hφ⟩ := ih a
    choose ψ hψ using fun q => ih (Fin.snoc a (rep q))
    refine ⟨φ ⊓ (BoundedFormula.iInf (fun q => (ψ q).ex) ⊓ (BoundedFormula.iSup ψ).all), ?_⟩
    intro N _ v b
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
      BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iSup,
      hφ, hψ, Nat.cast_succ, BFEquiv.add_one]
    constructor
    · rintro ⟨h, forth, back⟩
      refine ⟨h, fun x => ?_, fun y => ?_⟩
      · obtain ⟨y, hy⟩ := forth (index x)
        exact ⟨y, (same x).trans hy⟩
      · obtain ⟨q, hq⟩ := back y
        exact ⟨rep q, hq⟩
    · rintro ⟨h, forth, back⟩
      refine ⟨h, fun q => forth (rep q), fun y => ?_⟩
      obtain ⟨x, hx⟩ := back y
      exact ⟨index x, (same x).symm.trans hx⟩

open HubFormulas

variable {M N : Type} [lang.Structure M] [lang.Structure N]

/-- The finite-depth class of a graph tuple is defined by one parameter-free
formula, uniformly across all target structures. -/
theorem graph_bf_formula (d : ℕ) {n : ℕ} (a : Fin n → M) :
    ∃ φ : lang.Formula (Fin n), ∀ {V : Type} [lang.Structure V] (b : Fin n → V),
      φ.Realize b ↔ BFEquiv (L := lang) (d : Ordinal.{0}) n a b := by
  have : Subsingleton (Σ k, lang.Relations k) := by
    constructor
    rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩
    rfl
  obtain ⟨φ, hφ⟩ := finite_bf_diagram (L := lang) d a
  refine ⟨Formula.relabel (Sum.elim Empty.elim id) φ.toFormula, fun {V} _ b => ?_⟩
  rw [Formula.realize_relabel, BoundedFormula.realize_toFormula, hφ]
  rfl

/-- Tuples with the same first-order graph type agree at depth ω. -/
theorem graph_bf_omega {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (same : ∀ φ : lang.Formula (Fin n), φ.Realize a ↔ φ.Realize b) :
    BFEquiv (L := lang) (ω : Ordinal.{0}) n a b := by
  apply (BFEquiv.limit isSuccLimit_omega0 a b).mpr
  intro β hβ
  obtain ⟨d, rfl⟩ := lt_omega0.mp hβ
  obtain ⟨φ, hφ⟩ := graph_bf_formula d a
  exact (hφ b).mp ((same φ).mp ((hφ a).mpr (BFEquiv.refl _ a)))

/-- At depth ω the graph back-and-forth type is exactly the complete
first-order type, even over different carriers. -/
theorem graph_bf_omega_iff {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    BFEquiv (L := lang) (ω : Ordinal.{0}) n a b ↔
      ∀ φ : lang.Formula (Fin n), φ.Realize a ↔ φ.Realize b := by
  refine ⟨fun h φ => ?_, graph_bf_omega⟩
  let ψ : lang.BoundedFormula Empty n := BoundedFormula.relabel Sum.inr φ
  have low := BoundedFormulaInf.qrank_toInf_lt_omega0 (ι := ℕ) ψ
  have eq := h.realize_iff_of_qrank_le ψ.toInf (Ordinal.lift_le.mpr low.le) default default
  simpa only [ψ, BoundedFormula.realize_toInf, Formula.realize_relabel_sumInr] using eq

/-- At any fixed finite depth, every tuple in an elementary extension
has a matching tuple in the smaller structure. -/
theorem graph_bf_finite_of_elementaryEmbedding (e : M ↪ₑ[lang] N) (d n : ℕ) (a : Fin n → N) :
    ∃ b : Fin n → M, BFEquiv (L := lang) (d : Ordinal.{0}) n a b := by
  have empty := graph_bf_omega (a := e ∘ (Fin.elim0 : Fin 0 → M)) (b := Fin.elim0)
    (fun φ => e.map_formula φ Fin.elim0)
  have le : (d : Ordinal.{0}) + n ≤ ω := by
    rw [← Nat.cast_add]
    exact (natCast_lt_omega0 _).le
  obtain ⟨b, hb⟩ := (empty.mono le).exists_bfEquiv_append n a
  refine ⟨b, ?_⟩
  simpa only [Function.comp_def, Fin.append_right] using hb.comp (Fin.natAdd 0)

end VCSimpler.FO.TriangleGraph.Wide
