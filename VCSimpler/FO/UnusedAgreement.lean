module

public import VCSimpler.FO.TriangleThinness
import VCSimpler.FO.AuxiliaryWeakLimit
import VCSimpler.FO.GraphElementaryRank

/-! # Counting unused centers by back-and-forth agreement

A match at ω preserves each named sort separately. Agreement of the
empty tuples at ω + ω gives such matches for arbitrarily long finite
tuples, hence preserves every finite lower bound on the unused count.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem unusedCount_le_of_agree
    (h : @BFEquiv lang _ V W (model G) (model H) (ω + ω : Ordinal.{0}) 0 Fin.elim0 Fin.elim0) :
    Auxiliary.unusedCount G ≤ Auxiliary.unusedCount H := by
  let := model G
  let := model H
  let := T2.decode Auxiliary.lang G
  let := T2.decode Auxiliary.lang H
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  unfold Auxiliary.unusedCount at hn ⊢
  rw [Set.le_encard_iff_exists_fin_injective] at hn ⊢
  obtain ⟨a, unused, inj⟩ := hn
  let x := Subtype.val ∘ a
  have le : (ω : Ordinal.{0}) + n ≤ ω + ω := add_le_add le_rfl (natCast_lt_omega0 n).le
  obtain ⟨y, hy⟩ := (h.mono le).exists_bfEquiv_append n x
  have matchXY : BFEquiv (L := lang) (ω : Ordinal.{0}) n x y := by
    simpa only [Function.comp_def, Fin.append_right] using hy.comp (Fin.natAdd 0)
  have same := graph_bf_omega_iff.mp matchXY
  have own (i : Fin n) : Owner H (y i) :=
    (T2.realize_center H y i).mp ((same (T2.center i)).mp
      ((T2.realize_center G x i).mpr (a i).property))
  let b (i : Fin n) : {w // Owner H w} := ⟨y i, own i⟩
  have decoded (φ : Auxiliary.lang.Formula (Fin n)) : φ.Realize a ↔ φ.Realize b :=
    (Auxiliary.PrimeModel.readOwners G id φ x (fun i => (a i).property)).symm.trans
      ((same _).trans (Auxiliary.PrimeModel.readOwners H id φ y own))
  refine ⟨b, ?_, ?_⟩
  · intro i s
    have sort : Auxiliary.InSort s (a i) ↔ Auxiliary.InSort s (b i) := by
      simpa only [Formula.realize_rel₁, Term.realize_var, Auxiliary.InSort] using
        decoded (s.symbol.formula₁ (.var i))
    exact (not_congr sort).mp (unused i s)
  · intro i j eq
    exact inj (Subtype.ext ((matchXY.sameAtomicType.eq_iff i j).mpr (congrArg Subtype.val eq)))

/-- Empty-tuple agreement at ω + ω preserves the number of unused centers,
with all infinite counts represented by ⊤. No graph theory axioms are needed. -/
theorem unusedCount_of_agree
    (h : @BFEquiv lang _ V W (model G) (model H) (ω + ω : Ordinal.{0}) 0 Fin.elim0 Fin.elim0) :
    Auxiliary.unusedCount G = Auxiliary.unusedCount H := by
  let := model G
  let := model H
  exact le_antisymm (unusedCount_le_of_agree h) (unusedCount_le_of_agree h.symm)

end VCSimpler.FO.TriangleGraph.Wide
