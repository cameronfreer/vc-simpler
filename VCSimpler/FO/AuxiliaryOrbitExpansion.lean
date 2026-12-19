module

public import VCSimpler.FO.AuxiliaryWeakLimitOrbit
public import Mathlib.ModelTheory.Fraisse

/-! # The orbit expansion in Proposition 3.6

Name the induced finite graph diagrams whose sets of compatible complete
types are singletons. The choice of language depends only on T. Each new
predicate has an existential definition in adjacency alone.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitExpansion

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open PrimeModel TriangleGraph
open scoped TriangleGraph

/-- A finite rooted graph diagram isolating a single type over the empty set. -/
def Witness (n : ℕ) :=
  {d : GraphAge.Diagram (Fin n) // ∃ p, d.types graphTheory = {p}}

instance (n : ℕ) : Countable (Witness n) := by
  let code : Witness n → Σ k, SimpleGraph (Fin k) × (Fin n ↪ Fin k) :=
    fun d => ⟨d.val.n,d.val.graph,d.val.root⟩
  apply Function.Injective.countable (f := code)
  rintro ⟨⟨k,g,r⟩,_⟩ ⟨⟨l,h,s⟩,_⟩ eq
  change (⟨k,g,r⟩ : Σ k, SimpleGraph (Fin k) × (Fin n ↪ Fin k)) = ⟨l,h,s⟩ at eq
  cases eq
  rfl

def language : Language := ⟨fun _ => Empty,fun n => HubFormulas.Rel n ⊕ Witness n⟩

instance : language.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

instance (n : ℕ) : Countable (language.Relations n) := by
  change Countable (HubFormulas.lang.Relations n ⊕ Witness n)
  infer_instance

instance : Countable language.Symbols := by
  have : ∀ n, Countable (language.Functions n) := fun _ => inferInstanceAs (Countable Empty)
  unfold Language.Symbols
  infer_instance

def inclusion : HubFormulas.lang →ᴸ language where
  onFunction := fun {_} f => nomatch f
  onRelation := fun {_} r => Sum.inl r

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

/-- Keep adjacency and interpret each new predicate by occurrence of the
specified induced graph over the tuple, including all its nonedges. -/
@[instance_reducible] def model (G : SimpleGraph V) : language.Structure V where
  funMap f := nomatch f
  RelMap {k} r x := match (r : HubFormulas.Rel k ⊕ Witness k) with
    | .inl s => (HubFormulas.model G).RelMap s x
    | .inr d => letI := HubFormulas.model G; d.val.Occurs x

theorem expansion (G : SimpleGraph V) :
    letI := HubFormulas.model G
    letI := model G
    inclusion.IsExpansionOn V := by
  let := HubFormulas.model G
  let := model G
  exact ⟨fun {_} f => (nomatch f),fun _ _ => rfl⟩

def symbol (d : Witness n) : language.Relations n := Sum.inr d

theorem witness_def (G : SimpleGraph V) (d : Witness n) :
    letI := HubFormulas.model G
    d.val.formula.IsExistential ∧
      ∀ x : Fin n → V, (model G).RelMap (symbol d) x ↔ d.val.formula.Realize x := by
  let := HubFormulas.model G
  exact ⟨d.val.formula_existential,fun x => (d.val.realize_formula x).symm⟩

/-- Every graph automorphism acts on the expansion by the same permutation. -/
def lift (σ : G ≃g G) :
    letI := model G
    V ≃[language] V := by
  let := model G
  let := HubFormulas.model G
  refine { toEquiv := σ.toEquiv, map_fun' := fun {_} f => (nomatch f), map_rel' := ?_ }
  intro k r x
  rcases r with r | d
  · cases r
    exact σ.map_rel_iff
  change d.val.Occurs (σ ∘ x) ↔ d.val.Occurs x
  constructor
  · rintro ⟨f,hf,adj⟩
    refine ⟨f.trans σ.symm.toEquiv.toEmbedding,fun i => ?_,fun i j => ?_⟩
    · exact (congrArg σ.symm (hf i)).trans (σ.symm_apply_apply _)
    · exact σ.symm.map_rel_iff.trans (adj i j)
  · rintro ⟨f,hf,adj⟩
    exact ⟨f.trans σ.toEquiv.toEmbedding,fun i => congrArg σ (hf i),
      fun i j => σ.map_rel_iff.trans (adj i j)⟩

/-- Every injective tuple in the candidate satisfies a single named relation
whose realizations are precisely its automorphic images. -/
theorem named_orbit [Countable V] (a : GraphCandidate G) (m : AgeProof.Models G)
    (x : Fin n → V) (inj : Function.Injective x) :
    ∃ d : Witness n, (model G).RelMap (symbol d) x ∧
      ∀ y : Fin n → V, (model G).RelMap (symbol d) y ↔
        ∃ σ : G ≃g G, ∀ i, σ (x i) = y i := by
  obtain ⟨o⟩ := (graph_partition G m).centers.nonempty
  have : Nonempty V := ⟨o.val⟩
  obtain ⟨d,hx,one,orb⟩ := a.isolating_diagram m x inj
  exact ⟨⟨d.val,_,one⟩,hx,orb⟩

/-- A finite partial map preserving the named witnesses extends even if
only forward preservation has been supplied. -/
theorem extend_tuple [Countable V] (a : GraphCandidate G) (m : AgeProof.Models G)
    (x y : Fin n → V) (inj : Function.Injective x)
    (pres : ∀ d : Witness n, (model G).RelMap (symbol d) x → (model G).RelMap (symbol d) y) :
    letI := model G
    ∃ σ : V ≃[language] V, ∀ i, σ (x i) = y i := by
  let := model G
  obtain ⟨d,hx,orb⟩ := named_orbit a m x inj
  obtain ⟨σ,hσ⟩ := (orb y).mp (pres d hx)
  exact ⟨lift σ,hσ⟩

/-- Ordinary ultrahomogeneity of the relational expansion, extending
every embedding of a finitely generated substructure to an automorphism. -/
theorem ultrahomogeneous [Countable V] (a : GraphCandidate G) (m : AgeProof.Models G) :
    letI := model G
    language.IsUltrahomogeneous V := by
  let := model G
  intro S fg f
  have : Finite S := fg.finite
  let _ := Fintype.ofFinite S
  let e := (Fintype.equivFin S).symm
  obtain ⟨σ,hσ⟩ := extend_tuple a m (S.subtype ∘ e) (f ∘ e)
    (S.subtype.injective.comp e.injective) (fun d h =>
      (f.map_rel (symbol d) e).mpr ((S.subtype.map_rel (symbol d) e).mp h))
  refine ⟨σ,?_⟩
  ext x
  obtain ⟨i,rfl⟩ := e.surjective x
  exact (hσ i).symm

theorem exists_ultrahomogeneous :
    ∃ M : NatModel graphTheory, GraphCandidate M.graph ∧
      letI := model M.graph
      language.IsUltrahomogeneous ℕ := by
  obtain ⟨M,a⟩ := exists_graph
  exact ⟨M,a,ultrahomogeneous a M.satisfies⟩

end VCSimpler.FO.Auxiliary.OrbitExpansion
