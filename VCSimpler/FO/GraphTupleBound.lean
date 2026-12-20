module

public import VCSimpler.FO.WideRankFormula
public import VCSimpler.FO.WideCountExceptional

/-! # Bounding the number of graph tuple types by the number of center types -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal Cardinal TauCeti CutLift

variable {V : Type} {G : SimpleGraph V}

/-- The type at depth ω gives the finite triangle diagram. Once that is fixed,
the type of the tuple of centers suffices for every further comparison. -/
theorem tuple_card_of_owner_code (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    {κ : Cardinal.{0}} (large : ℵ₀ ≤ κ) (δ : Ordinal.{0}) (n : ℕ)
    {Q : Type} (small : #Q ≤ κ) (f : (Fin n → Center G) → Q)
    (classifies : letI := T2.decode Auxiliary.lang G
      ∀ a b, f a = f b → BFEquiv (L := Auxiliary.lang) δ n a b) :
    letI := model G
    #(Quotient (bfTupleSetoid lang (fun _ : Unit => V) δ n)) ≤ κ := by
  let := model G
  let := T2.decode Auxiliary.lang G
  let S (β : Ordinal.{0}) := bfTupleSetoid lang (fun _ : Unit => V) β n
  let : Countable (Quotient (S ω)) := countable_bfTupleSetoid G sat ω omega0_lt_omega_one n
  choose owner spec using exists_owners (n := n) (decode_model Auxiliary.theory G sat).2.laws
  let code (q : Quotient (S δ)) := (Quotient.mk (S ω) q.out, f (owner q.out.2))
  have inj : Function.Injective code := by
    intro p q h
    have low : BFEquiv (L := lang) (ω + 0) n p.out.2 q.out.2 := by
      rw [add_zero]
      exact bfTupleSetoid_apply.mp (Quotient.exact (congrArg Prod.fst h))
    have high := graph_bf_of_owner_upgrade sat sat (spec p.out.2) (spec q.out.2) low
      (fun _ => classifies _ _ (congrArg Prod.snd h))
    rw [← Quotient.out_eq p, ← Quotient.out_eq q]
    exact Quotient.sound (bfTupleSetoid_apply.mpr high)
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.mul_le_of_le large (mk_le_aleph0.trans large) small

/-- A graph with uncountable process rank has an infinite survivor system.
The height of that system bounds the number of labels needed on a finite cut. -/
theorem infinite_system_of_high_rank (sat : letI := model G; V ⊨ Auxiliary.graphTheory)
    (high : ω₁ ≤ processRank G) :
    ∃ α, Auxiliary.InfiniteSystemAt G α ∧ α ≤ processRank G := by
  by_cases sys : ∃ α, Auxiliary.InfiniteSystemAt G α
  · obtain ⟨α,h⟩ := sys
    exact ⟨α,h,le_add_self.trans (rank_lower_of_height sat h)⟩
  obtain ⟨M,_,eq⟩ := WideCount.exceptional_representative sat sys
  exact (high.not_gt ((congrArg Sigma.fst eq).symm.trans_lt
    (processRank_lt_omega_one M.graph))).elim

end VCSimpler.FO.TriangleGraph.Wide
