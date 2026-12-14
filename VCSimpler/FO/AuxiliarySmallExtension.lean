module

public import VCSimpler.FO.AuxiliarySmall

/-! # Elementary extensions with bounded thresholds

The realization argument also works with the entire countable model
as the tuple. Consequently a countable family of bounded graph models
suffices as targets of elementary embeddings from all countable models.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Smallness

open FirstOrder FirstOrder.Language TriangleGraph

variable {L : Language.{0,0}} {T : L.Theory} {M N : Type}

/-- Realizing the type of the identity tuple realizes the elementary diagram. -/
theorem elementary_of_realized [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ T] [N ⊨ T] (h : T.typeOf (id : M → M) ∈ T.realizedTypes N M) :
    Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨⟨v,?_⟩⟩
  intro n φ x
  have eq := Theory.CompleteType.formula_mem_typeOf (T := T) (v := v)
    (φ := Formula.relabel x φ)
  rw [hv,Theory.CompleteType.formula_mem_typeOf,Formula.realize_relabel,
    Formula.realize_relabel] at eq
  exact eq.symm

theorem auxiliary_extension [lang.Structure M] [Countable M] (h : M ⊨ theory) :
    ∃ A : Theory.ModelType.{0,0,0} theory, Countable A ∧
      ¬ ((model_iff A).mp A.is_model).order.Cofinal ∧ Nonempty (M ↪ₑ[lang] A) := by
  have := infinite M h
  obtain ⟨A,c,r,b⟩ := auxiliary_realization (theory.typeOf (id : M → M))
  exact ⟨A,c,b,elementary_of_realized r⟩

/-- All the named thresholds have a common strict upper bound. -/
def Bounded (G : NatModel graphTheory) : Prop :=
  letI := HubFormulas.model G.graph
  ∃ x : ℕ, ∀ i, (graphAbove i).Realize (fun _ => x)

theorem Bounded.missing {G : NatModel graphTheory} (h : Bounded G) :
    ¬ ∃ ξ, GraphHeight G.graph ξ := by
  obtain ⟨x,hx⟩ := h
  exact no_height _ x hx

theorem graph_extension [HubFormulas.lang.Structure M] [Countable M] (h : M ⊨ graphTheory) :
    ∃ G : NatModel graphTheory, Bounded G ∧ Nonempty (M ↪ₑ[HubFormulas.lang] graphModel G) := by
  obtain ⟨f,_,_⟩ := graph_bounds M h
  have : Nonempty M := ⟨f 0⟩
  obtain ⟨G,r,b⟩ := graph_realization (graphTheory.typeOf (id : M → M))
  exact ⟨G,b,elementary_of_realized r⟩

/-- One countable family of bounded graphs works for all countable
models of the original graph theory, simultaneously in every arity. -/
theorem countable_graph_targets :
    ∃ S : Set (NatModel graphTheory), S.Countable ∧ (∀ G ∈ S, Bounded G) ∧
      ∀ (M : Type) [Countable M] [HubFormulas.lang.Structure M], M ⊨ graphTheory →
        ∃ G ∈ S, Nonempty (M ↪ₑ[HubFormulas.lang] graphModel G) := by
  let K := NatModel.isoClass '' {G : NatModel graphTheory | Bounded G}
  have small : K.Countable :=
    Exceptional.missing.mono (Set.image_mono fun _ h => Bounded.missing h)
  have := small.to_subtype
  choose rep b eq using fun k : K => k.property
  refine ⟨Set.range rep,Set.countable_range _,?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact b k
  intro M _ _ h
  obtain ⟨G,bG,⟨e⟩⟩ := graph_extension h
  let k : K := ⟨_,G,bG,rfl⟩
  have iso : Nonempty (graphModel G ≃[HubFormulas.lang] graphModel (rep k)) :=
    (NatModel.model_equiv_iff _ _).mpr
      ((NatModel.isoClass_eq G (rep k)).mp (eq k).symm)
  obtain ⟨f⟩ := iso
  exact ⟨rep k,Set.mem_range_self _,⟨f.toElementaryEmbedding.comp e⟩⟩

end VCSimpler.FO.Auxiliary.Smallness
