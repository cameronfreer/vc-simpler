module

public import VCSimpler.FO.GraphCardinality
public import VCSimpler.FO.GraphRankAgreement
import VCSimpler.FO.GraphReflection

/-! # Countable representatives at countable process rank

At an infinite countable depth β, reflect each tuple into a countable model.
A countable family representing empty tuples at β + ω then supplies
representatives at depth β for all finite arities at once.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti

private theorem match_tuple {M N : Type} [lang.Structure M] [lang.Structure N]
    {β : Ordinal.{0}}
    (h : BFEquiv (L := lang) (β + ω) 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N))
    {n : ℕ} (a : Fin n → M) : ∃ b : Fin n → N, BFEquiv (L := lang) β n a b := by
  have le : β + n ≤ β + ω := add_le_add le_rfl (natCast_lt_omega0 n).le
  obtain ⟨b, hb⟩ := (h.mono le).exists_bfEquiv_append n a
  refine ⟨b, ?_⟩
  simpa only [Function.comp_def, Fin.append_right] using hb.comp (Fin.natAdd 0)

variable {V : Type} (G : SimpleGraph V)

private theorem countable_of_reflection {β : Ordinal.{0}} (small : β < ω₁) (n : ℕ)
    (reflect : ∀ a : Fin n → V, ∃ (M : NatModel Auxiliary.graphTheory) (b : Fin n → ℕ),
      @BFEquiv lang _ V ℕ (model G) (model M.graph) β n a b) :
    letI := model G
    Countable (Quotient (bfTupleSetoid lang (fun _ : Unit => V) β n)) := by
  let := model G
  obtain ⟨s, hs, cover⟩ := countable_agree_representatives (β + ω)
    (isPrincipal_add_omega 1 small omega0_lt_omega_one)
  have := hs.to_subtype
  let S := bfTupleSetoid lang (fun _ : Unit => V) β n
  have rep (q : Quotient S) : ∃ p : s × (Fin n → ℕ),
      @BFEquiv lang _ V ℕ (model G) (model p.1.val.graph) β n q.out.2 p.2 := by
    obtain ⟨M, b, hb⟩ := reflect q.out.2
    obtain ⟨N, hN, e⟩ := cover M
    obtain ⟨c, hc⟩ := @match_tuple ℕ ℕ (model M.graph) (model N.graph) β e n b
    exact ⟨(⟨N, hN⟩, c), @BFEquiv.trans lang _ V ℕ ℕ (model G) (model M.graph)
      (model N.graph) n _ _ _ β hb hc⟩
  choose f hf using rep
  apply Function.Injective.countable (f := f)
  intro q r e
  have h := hf q
  rw [e] at h
  rw [← Quotient.out_eq q, ← Quotient.out_eq r]
  let := model (f r).1.val.graph
  exact Quotient.sound (bfTupleSetoid_apply.mpr (h.trans (hf r).symm))

variable (sat : letI := model G; V ⊨ Auxiliary.graphTheory)

include sat

/-- Present the reflecting induced subgraph on the fixed carrier ℕ. -/
private theorem reflect_nat {β : Ordinal.{0}} (inf : ω ≤ β) (small : β < ω₁)
    (ih : letI := model G
          ∀ γ < β, ∀ n, Countable (Quotient (bfTupleSetoid lang (fun _ : Unit => V) γ n)))
    {n : ℕ} (a : Fin n → V) :
    ∃ (M : NatModel Auxiliary.graphTheory) (b : Fin n → ℕ),
      @BFEquiv lang _ V ℕ (model G) (model M.graph) β n a b := by
  let := model G
  obtain ⟨S, b, count, _, _, satS, h⟩ := graph_reflection G inf small ih sat a
  let := model (G.induce S)
  obtain ⟨M, iso⟩ := Auxiliary.graphTheory_on_nat (G.induce S) satS
  let := model M.graph
  obtain ⟨e⟩ := (NatModel.model_equiv_iff _ _).mpr iso
  exact ⟨M, e ∘ b, h.trans (e.bfEquiv β b)⟩

/-- Each countable depth has only countably many tuple classes at any fixed arity. -/
theorem countable_bfTupleSetoid (β : Ordinal.{0}) (small : β < ω₁) (n : ℕ) :
    letI := model G
    Countable (Quotient (bfTupleSetoid lang (fun _ : Unit => V) β n)) := by
  let := model G
  induction β using WellFoundedLT.induction generalizing n with
  | ind β ih =>
    rcases lt_or_ge β ω with fin | inf
    · obtain ⟨d, rfl⟩ := lt_omega0.mp fin
      have : Subsingleton (Σ k, lang.Relations k) := by
        constructor
        rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩
        rfl
      exact @Finite.to_countable _ (finite_bfTupleSetoid lang (fun _ : Unit => V) d n)
    · exact countable_of_reflection G small n
        (reflect_nat G sat inf small (fun γ lt => ih γ lt (lt.trans small)))

/-- A graph model of countable process rank belongs to the Scott class
of a model on the natural numbers. -/
theorem countable_representative_of_processRank_lt (low : processRank G < ω₁) :
    ∃ M : NatModel Auxiliary.graphTheory, GraphClass Auxiliary.graphTheory M.graph G := by
  let β := processRank G
  have small : β + ω < ω₁ := isPrincipal_add_omega 1 low omega0_lt_omega_one
  obtain ⟨M, b, h⟩ := reflect_nat G sat le_add_self small
    (fun γ lt => countable_bfTupleSetoid G sat γ (lt.trans small)) Fin.elim0
  rw [Subsingleton.elim b Fin.elim0] at h
  let := model G
  let := model M.graph
  exact ⟨M, sat, potentialIso_of_bfEquiv_add_omega (δ := β) le_rfl h⟩

end VCSimpler.FO.TriangleGraph.Wide
