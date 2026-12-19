module

public import VCSimpler.FO.AuxiliaryExceptionIso
public import VCSimpler.FO.UnsignedTerminalGraph

/-! # Counting exceptional graph presentations

The order and near path code and the number of unused centers count
all presentations lacking a system height. The remaining exceptional
presentations have a finite surviving system.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Exceptional

open FirstOrder FirstOrder.Language TriangleGraph TriangleGraph.NatModel
open scoped Classical ENat

abbrev Code := (TailCase × WithTop ℕ) × ℕ∞

/-- Code of the decoded centers, defined for every presentation. -/
noncomputable def graphCode (G : NatModel graphTheory) : Code :=
  letI := T2.decode lang G.graph
  let L := (model_iff _).mp (TriangleGraph.decode_model theory G.graph G.satisfies).1
  (orderPathCode L.order L.nodes L.marks, unusedCount G.graph)

/-- The code is complete on presentations which have no cofinal
marked path. Only the first presentation needs this assumption. -/
theorem graph_iso (G H : NatModel graphTheory)
    (miss : ¬ ∃ ξ, GraphHeight G.graph ξ) (eq : graphCode G = graphCode H) :
    Nonempty (G.graph ≃g H.graph) := by
  let := T2.decode lang G.graph
  let := T2.decode lang H.graph
  let A := (model_iff _).mp (TriangleGraph.decode_model theory G.graph G.satisfies).1
  let B := (model_iff _).mp (TriangleGraph.decode_model theory H.graph H.satisfies).1
  apply (graph_iso_iff _ _ G.satisfies H.satisfies).mpr
  refine isomorphic A B ?_ (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  intro h
  obtain ⟨ξ,hξ,_⟩ := (hasHeight_iff A).mpr h
  exact miss ⟨ξ,hξ⟩

/-- Unconditional countability of the isomorphism classes in the
exceptional models lemma, including the case of an empty near path. -/
theorem missing :
    (isoClass '' {M : NatModel graphTheory | ¬ ∃ ξ, GraphHeight M.graph ξ}).Countable := by
  let S := {M : NatModel graphTheory | ¬ ∃ ξ, GraphHeight M.graph ξ}
  let K := graphCode '' S
  choose f hf he using fun k : K => k.property
  apply (Set.countable_range fun k => isoClass (f k)).mono
  rintro _ ⟨G,hG,rfl⟩
  let k : K := ⟨_,G,hG,rfl⟩
  exact ⟨k,(isoClass_eq _ _).mpr (graph_iso (f k) G (hf k) (he k))⟩

/-- The exact exceptional field, using the system lifting input also
required by the countable fibres. -/
theorem of_lifts (lift : Terminal.Lifts) :
    (isoClass '' {M : NatModel graphTheory | ¬ ∃ ξ, InfiniteSystemAt M.graph ξ}).Countable :=
  Terminal.exceptional lift missing

/-- In fact lifting is needed here only for finite surviving systems. -/
def FiniteLifts : Prop :=
  ∀ {M N : Type} [Countable M] [Countable N] [lang.Structure M] [lang.Structure N]
    (A : Laws M) (B : Laws N) (c : A.order.Cofinal) (d : B.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} (hp : MarkedPath p) (hq : MarkedPath q)
    [Finite (Survival.Point A p)] [Finite (Survival.Point B q)],
    (unused M).encard = (unused N).encard →
    Nonempty (Unsigned.System.Iso (Survival.system (l := A) c hp)
      (Survival.system (l := B) d hq)) → Nonempty (M ≃[lang] N)

theorem of_finite_lifts (lift : FiniteLifts) :
    (isoClass '' {M : NatModel graphTheory | ¬ ∃ ξ, InfiniteSystemAt M.graph ξ}).Countable := by
  let S := {M : NatModel graphTheory | ∃ k, Terminal.FiniteAt M k}
  have small : (isoClass '' S).Countable := by
    let K := {k | ∃ M, Terminal.FiniteAt M k}
    choose f hf using fun k : K => k.property
    apply (Set.countable_range fun k => isoClass (f k)).mono
    rintro _ ⟨G,⟨k,hG⟩,rfl⟩
    let j : K := ⟨k,G,hG⟩
    let H := f j
    refine ⟨j,(isoClass_eq H G).mpr ?_⟩
    let := T2.decode lang H.graph
    let := T2.decode lang G.graph
    obtain ⟨u,A,c,p,hp,fs,es⟩ := (show Terminal.FiniteAt H k from hf j)
    obtain ⟨v,B,d,q,hq,ft,et⟩ := hG
    apply (graph_iso_iff H.graph G.graph H.satisfies G.satisfies).mpr
    exact lift A B c d hp hq (u.trans v.symm)
      (Unsigned.System.Terminal.finite_iso (es.trans et.symm))
  apply (missing.union small).mono
  rintro _ ⟨G,hG,rfl⟩
  by_cases h : ∃ ξ, GraphHeight G.graph ξ
  · obtain ⟨ξ,h⟩ := h
    let := T2.decode lang G.graph
    obtain ⟨A,c,p,hp,hs⟩ := h
    have fin : Finite (@Survival.Point _ _ (Classical.typeDecidableEq _) A p) := by
      by_contra! inf
      exact hG ⟨ξ,A,c,p,hp,inf,hs⟩
    exact .inr ⟨G,⟨(_, _),rfl,A,c,p,hp,fin,rfl⟩,rfl⟩
  · exact .inl ⟨G,h,rfl⟩

end VCSimpler.FO.Auxiliary.Exceptional
