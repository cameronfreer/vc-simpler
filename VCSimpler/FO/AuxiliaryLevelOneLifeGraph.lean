module

public import VCSimpler.FO.AuxiliaryLevelOneLifeOrbits
public import VCSimpler.FO.AuxiliaryIsolatedGraph

/-! # Infinitely many orbits inside one isolated type in S and T -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language
open TriangleGraph (Owner Presents reports)
open scoped Classical

variable {M V : Type} [lang.Structure M]

/-- Path-model statement for the actual auxiliary theory. Each finite
lifetime occurs infinitely often. There are countably many distinct orbits
even after restricting the action to the level-one edges. -/
theorem path_model_lifetimes [Countable M] (sat : M ⊨ theory)
    (co : ((model_iff M).mp sat).order.Cofinal) (near : ∀ i, NearLevel M i) :
    (∃ p : ℕ → M, MarkedPath p ∧ ∀ i, Set.Infinite {x : M | DiesAt p x i}) ∧
      Nonempty (↥(levelOneOrbits M) ≃ ℕ) := by
  let L := (model_iff M).mp sat
  obtain ⟨p,path,_⟩ := existsUnique_markedPath L.order L.nodes L.marks co near
  exact ⟨⟨p,path,infinite_diesAt L path⟩,countably_infinite_levelOneOrbits L co path⟩

section Presentation

variable {G : SimpleGraph V} {u : M → V}

/-- A graph automorphism restricts to an auxiliary automorphism with the
same action on every center. This direction needs no countability. -/
theorem descends_aut [Infinite M] (pres : Presents G u (reports lang M)) :
    letI := HubFormulas.model G
    ∀ F : V ≃[HubFormulas.lang] V, ∃ e : M ≃[lang] M, ∀ x, F (u x) = u (e x) := by
  let := HubFormulas.model G
  intro F
  let f : G ≃g G := {
    toEquiv := F.toEquiv
    map_rel_iff' := fun {a b} => F.map_rel HubFormulas.adj ![a,b] }
  obtain ⟨g,hg⟩ := pres.descend_structure pres f.toEmbedding
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := (pres.owner _).mp ((pres.owns y).map f.symm.toEmbedding)
    refine ⟨x,pres.inj ?_⟩
    exact (congrFun hg x).symm.trans ((congrArg f hx.symm).trans (f.apply_symm_apply _))
  exact ⟨{ toEquiv := Equiv.ofBijective g ⟨g.injective,sur⟩
           map_fun' := g.map_fun'
           map_rel' := g.map_rel' },fun x => congrFun hg x⟩

/-- On a countable presentation the equivalence of center orbits holds
in both directions. -/
theorem center_aut_iff [Countable V] [Infinite M] (pres : Presents G u (reports lang M))
    (x y : M) :
    letI := HubFormulas.model G
    (∃ F : V ≃[HubFormulas.lang] V, F (u x) = u y) ↔ ∃ e : M ≃[lang] M, e x = y := by
  let := HubFormulas.model G
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨e,he⟩ := descends_aut pres F
    exact ⟨e,pres.inj ((he x).symm.trans h)⟩
  · rintro ⟨e,rfl⟩
    obtain ⟨F,he⟩ := pres.lift_structure pres e
    exact ⟨{ toEquiv := F.toEquiv
             map_fun' := fun {_} a => nomatch a
             map_rel' := by intro n R v; cases R; exact F.map_rel_iff },he x⟩

end Presentation

/-- Orbits under all automorphisms of the pure adjacency structure, restricted
to the definable domain of the level-one type. -/
def graphEdgeOrbits (V : Type) [HubFormulas.lang.Structure V] : Set (Set V) :=
  (fun x => Set.range fun F : V ≃[HubFormulas.lang] V => F x) ''
    {x : V | Rado.graphEdge.Realize (fun _ => x)}

/-- The path hypothesis is on the decoded structure. No center names or
path parameters occur in the graph automorphism group. -/
theorem infinite_graphEdgeOrbits (G : SimpleGraph V) :
    letI := HubFormulas.model G
    letI := TriangleGraph.T2.decode lang G
    ∀ h : V ⊨ graphTheory,
      let L := (model_iff _).mp (TriangleGraph.decode_model theory G h).1
      L.order.Cofinal → (∀ i, NearLevel {x // Owner G x} i) →
        Set.Infinite (graphEdgeOrbits V) := by
  let := HubFormulas.model G
  let := TriangleGraph.T2.decode lang G
  intro h L co near
  obtain ⟨sat,pres⟩ := TriangleGraph.decode_model theory G h
  have := infinite _ sat
  obtain ⟨p,path,_⟩ := existsUnique_markedPath L.order L.nodes L.marks co near
  obtain ⟨f,hf,sep⟩ := separated_lifetimes L co path
  let orb (i : ℕ) := Set.range fun F : V ≃[HubFormulas.lang] V => F (f i).val
  have inj : Function.Injective orb := by
    intro i j eq
    have mem : (f j).val ∈ orb i := by
      rw [eq]
      exact ⟨FirstOrder.Language.Equiv.refl HubFormulas.lang V,rfl⟩
    obtain ⟨F,hF⟩ := mem
    obtain ⟨e,he⟩ := descends_aut pres F
    exact (sep i j).mp ⟨e,pres.inj ((he (f i)).symm.trans hF)⟩
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨(f i).val,(Rado.realize_graphEdge G _).mpr ⟨f i,rfl,(hf i).1⟩,rfl⟩

end VCSimpler.FO.Auxiliary.Survival
