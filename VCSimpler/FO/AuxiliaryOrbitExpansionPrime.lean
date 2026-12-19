module

public import VCSimpler.FO.AuxiliaryOrbitExpansion
public import VCSimpler.FO.AuxiliaryPrimeEmbeddingGraph

/-! # Finite partial isomorphisms of the expanded prime graph -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitExpansion

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open PrimeModel TriangleGraph

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

/-- An automorphism of the expansion preserves the original adjacency relation. -/
def forget (G : SimpleGraph V) :
    letI := model G
    (V ≃[language] V) → (G ≃g G) := by
  let := model G
  intro σ
  exact ⟨σ.toEquiv,fun {x y} => σ.map_rel (inclusion.onRelation HubFormulas.adj) ![x,y]⟩

/-- Naming the diagrams does not change the group of permutations. -/
def automorphisms (G : SimpleGraph V) :
    letI := model G
    (G ≃g G) ≃ (V ≃[language] V) := by
  let := model G
  exact ⟨lift,forget G,fun _ => rfl,fun _ => rfl⟩

variable [Countable V]

/-- Every named witness is realized and defines one orbit. Different finite
diagrams can name the same orbit. -/
theorem witness_orbit (a : GraphCandidate G) (m : AgeProof.Models G) (d : Witness n) :
    ∃ x : Fin n → V, Function.Injective x ∧
      ∀ y : Fin n → V, (model G).RelMap (symbol d) y ↔
        ∃ σ : G ≃g G, ∀ i, σ (x i) = y i := by
  let := HubFormulas.model G
  have : V ⊨ graphTheory := m
  obtain ⟨o⟩ := (graph_partition G m).centers.nonempty
  have : Nonempty V := ⟨o.val⟩
  obtain ⟨p,hp⟩ := d.property
  have mem : p ∈ d.val.types graphTheory := by rw [hp]; exact Set.mem_singleton _
  obtain ⟨x,hx⟩ := AgeProof.occurs m (α := Fin n) ⟨d.val,p,mem⟩
  change d.val.Occurs x at hx
  have inj : Function.Injective x := by
    obtain ⟨f,hf,_⟩ := hx
    rw [← show f ∘ d.val.root = x from funext hf]
    exact f.injective.comp d.val.root.injective
  obtain ⟨c,_,hc,orb⟩ := a.isolating_diagram m x inj
  have same : d.val.types graphTheory = c.val.types graphTheory := by
    have h := (GraphAge.Diagram.mem_types graphTheory d.val x).mpr hx
    rw [hp,Set.mem_singleton_iff] at h
    rw [hp,hc,h]
  refine ⟨x,inj,fun y => ?_⟩
  change d.val.Occurs y ↔ _
  rw [← GraphAge.Diagram.mem_types graphTheory d.val y,same,GraphAge.Diagram.mem_types,orb]

/-- Extend a finite partial isomorphism by a graph automorphism whose lift
agrees on every element of the domain. Finiteness of the range follows
from the given isomorphism. -/
theorem extend_partial_iso (a : GraphCandidate G) (m : AgeProof.Models G) :
    letI := model G
    ∀ (S T : language.Substructure V), Finite S → ∀ f : S ≃[language] T,
      ∃ σ : G ≃g G, ∀ x : S, lift σ x.val = (f x).val := by
  let := model G
  intro S T fin f
  obtain ⟨σ,eq⟩ := ultrahomogeneous a m S Substructure.FG.of_finite
    (T.subtype.comp f.toEmbedding)
  exact ⟨forget G σ,fun x => (DFunLike.congr_fun eq x).symm⟩

/-- Ordinary Fraïssé limit for the age in the expanded language. -/
theorem fraisse_limit (a : GraphCandidate G) (m : AgeProof.Models G) :
    letI := model G
    language.IsFraisseLimit (language.age V) V := by
  let := model G
  exact ⟨ultrahomogeneous a m,rfl⟩

universe u

/-- The same graph on the natural numbers is prime and weakly homogeneous
in adjacency, and ultrahomogeneous after naming the diagram witnesses. -/
theorem exists_prime_expansion :
    ∃ M : NatModel graphTheory, GraphCandidate M.graph ∧
      GraphAge.WeaklyHomogeneous M.graph ∧ AgeProof.WeakExtension M.graph ∧
      (letI := model M.graph; language.IsUltrahomogeneous ℕ) ∧
      (letI := HubFormulas.model M.graph
       ∀ (Y : Type u) [HubFormulas.lang.Structure Y], Y ⊨ graphTheory →
         Nonempty (ℕ ↪ₑ[HubFormulas.lang] Y)) := by
  obtain ⟨M,a,h,w⟩ := exists_weak_limit
  exact ⟨M,a,h,w,ultrahomogeneous a M.satisfies,fun _ _ h => a.prime M.satisfies h⟩

end VCSimpler.FO.Auxiliary.OrbitExpansion
