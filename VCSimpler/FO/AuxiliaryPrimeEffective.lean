module

public import VCSimpler.FO.AuxiliaryPrimeEffectiveBase
public import VCSimpler.FO.AuxiliaryPrimeEffectiveLimit
public import VCSimpler.FO.AuxiliaryPrimeEmbeddingGraph
public import VCSimpler.FO.AuxiliaryEffectiveAgeWitness

/-! # A finite search criterion for a computable prime graph

Given an enumeration of the consequences and a cofinal enumeration of
weak amalgamation witnesses, construct a computable copy of the prime
model on the natural numbers. The same construction decides arbitrary
formulas with parameters from any initial segment of the copy.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open FirstOrder FirstOrder.Language EffectiveSearch EffectiveAge AgeProof PrimeModel
open TriangleGraph (NatModel)
open scoped EffectiveSearch.Graph

variable {G H : SimpleGraph ℕ} {p : ℕ → Code} {w : Code → Code}

/-- A single program for all initial segments of named parameters.
The inputs are the number of names and a graph formula code. -/
def ElementaryDiagram (G : SimpleGraph ℕ) : Prop :=
  letI := HubFormulas.model G
  ∃ d : ℕ × ℕ → Bool, Computable d ∧
    ∀ n (ψ : Test n), d (n,ψ.code) = true ↔ ψ.Realize Fin.val

theorem transfer (a : GraphCandidate G) (m : Models G) (e : H ≃g G) :
    Models H ∧ GraphCandidate H := by
  have transport {V W : Type} {A : SimpleGraph V} {B : SimpleGraph W}
      (f : A ≃g B) (b : Models B) : Models A := by
    let := HubFormulas.model A
    let := HubFormulas.model B
    obtain ⟨i⟩ := (NatModel.model_equiv_iff A B).mpr ⟨f⟩
    exact (StrongHomClass.elementarilyEquivalent i).theory_model_iff.mpr b
  have h := transport e m
  let := TriangleGraph.T2.decode lang G
  let := TriangleGraph.T2.decode lang H
  obtain ⟨f⟩ := (graph_iso_iff G H m h).mp ⟨e.symm⟩
  exact ⟨h,Candidate.map a f ((model_iff _).mp (TriangleGraph.decode_model theory H h).1)⟩

/-- With an age decision procedure alone, enumerable bases suffice
for a computable adjacency relation on a copy of the given candidate. -/
theorem computable_copy (a : GraphCandidate G) (m : Models G)
    (age : ComputablePred Valid) (s : EnumerableBases) :
    ∃ H : SimpleGraph ℕ, ComputableAdjacency H ∧ Nonempty (H ≃g G) := by
  have weak := (a.weak_limit m).1
  obtain ⟨w,p,_,cp,c⟩ := computable_chain m age ((supply_iff m weak).mpr s)
  exact ⟨_,computable_limit cp,c.isomorphic m weak⟩

/-- The witness at stage n settles the complete type of the first
n vertices. Its numerical code can be computed uniformly from n. -/
theorem Chain.reduction (c : Chain G w p) (m : Models G) (h : Models (limit p))
    (weak : GraphAge.WeaklyHomogeneous (limit p)) (n : ℕ) (ψ : Test n) :
    letI := HubFormulas.model (limit p)
    ψ.Realize Fin.val ↔ consequences graphTheory (witnessCode (w (p n)) ψ.code) := by
  let := HubFormulas.model (limit p)
  have : ℕ ⊨ graphTheory := h
  have cert := ((c.witness n).base m).witness h weak
  have hn := (c.size n).trans cert.1.1
  let d : graph (p (n+1)) ↪g limit p :=
    ⟨Fin.valEmbedding,fun {i j} => c.settled (n+1) i j⟩
  let f := d.comp (c.step n).emb
  rw [← code_witnessSentence _ hn ψ,consequences_code,
    ← graphTheory_isComplete.realize_sentence_iff _ ℕ,realize_witnessSentence (limit p)]
  refine ⟨fun yes => ⟨f,yes⟩,?_⟩
  rintro ⟨g,yes⟩
  obtain ⟨σ,eq⟩ := cert.2.2.2 f g
  let e : ℕ ≃[HubFormulas.lang] ℕ := {
    toEquiv := σ.toEquiv
    map_fun' := fun {_} a => nomatch a
    map_rel' := by intro k R v; cases R; exact σ.map_rel_iff }
  have agree : e ∘ (Fin.val : Fin n → ℕ) = g ∘ Fin.castLE hn :=
    funext fun i => eq (Fin.castLE hn i) (i.isLt.trans_le (c.size n))
  apply (StrongHomClass.realize_formula e ψ (v := Fin.val)).mp
  rwa [agree]

/-- This formulation accepts consequence enumerations from any
equivalent presentation of T. -/
theorem computable_queries (ha : REPred (consequences graphTheory)) :
    ComputablePred fun z : Code × ℕ => consequences graphTheory (witnessCode z.1 z.2) :=
  preimage (computable_codes graphTheory_isComplete ha GraphValidity.prim_sentence.computablePred)
    (Primrec.to_comp primrec_witnessCode)

theorem Chain.elementaryDiagram (c : Chain G w p) (m : Models G)
    (h : Models (limit p)) (weak : GraphAge.WeaklyHomogeneous (limit p))
    (cw : Computable w) (cp : Computable p) (ha : REPred (consequences graphTheory)) :
    ElementaryDiagram (limit p) := by
  let := HubFormulas.model (limit p)
  obtain ⟨d,cd,ed⟩ := ComputablePred.computable_iff.mp (computable_queries ha)
  let u (z : ℕ × ℕ) := (w (p z.1),z.2)
  have cu : Computable u := (cw.comp (cp.comp .fst)).pair .snd
  refine ⟨d ∘ u,cd.comp cu,fun n ψ => ?_⟩
  exact (iff_of_eq (congrFun ed (u (n,ψ.code)))).symm.trans
    (c.reduction m h weak n ψ).symm

universe u

/-- Proposition 3.6, conditional only on two enumerations. The first
provides the graph-age and formula decision procedures. The second
supplies finite bases over which we can perform the extension requests. -/
theorem exists_computable_prime (ha : REPred (consequences graphTheory)) (s : EnumerableBases) :
    ∃ M : NatModel graphTheory, ComputableAdjacency M.graph ∧ ElementaryDiagram M.graph ∧
      GraphCandidate M.graph ∧
      letI := HubFormulas.model M.graph
      ∀ (Y : Type u) [HubFormulas.lang.Structure Y], Y ⊨ graphTheory →
        Nonempty (ℕ ↪ₑ[HubFormulas.lang] Y) := by
  obtain ⟨M,a⟩ := exists_graph
  have weak := (a.weak_limit M.satisfies).1
  obtain ⟨w,p,cw,cp,c⟩ := computable_chain M.satisfies (computable_of_re ha)
    ((supply_iff M.satisfies weak).mpr s)
  obtain ⟨e⟩ := c.isomorphic M.satisfies weak
  obtain ⟨h,b⟩ := transfer a M.satisfies e
  exact ⟨⟨limit p,h⟩,computable_limit cp,c.elementaryDiagram M.satisfies h
    (b.weak_limit h).1 cw cp ha,b,fun _ _ y => b.prime h y⟩

theorem exists_computable_prime_of_axioms (ha : REPred (axiomCodes graphTheory))
    (s : EnumerableBases) :
    ∃ M : NatModel graphTheory, ComputableAdjacency M.graph ∧ ElementaryDiagram M.graph ∧
      GraphCandidate M.graph ∧
      letI := HubFormulas.model M.graph
      ∀ (Y : Type u) [HubFormulas.lang.Structure Y], Y ⊨ graphTheory →
        Nonempty (ℕ ↪ₑ[HubFormulas.lang] Y) :=
  exists_computable_prime (GraphValidity.re_consequences ha) s

end VCSimpler.FO.Auxiliary.PrimeEffective
