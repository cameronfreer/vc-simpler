module

public import VCSimpler.FO.AuxiliaryAgeEmbeddings
public import VCSimpler.FO.AuxiliaryPositive

/-! # Joint embedding, the age sentence and weak extension in graph models -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.AgeProof

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TriangleGraph TriangleGraph.CutLift
open scoped TriangleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

open GraphAge.Diagram

variable {A : SimpleGraph (Fin n)} {l : ℕ} {B : SimpleGraph (Fin l)}

theorem hereditary (h : InAge B) (f : A ↪g B) : InAge A := by
  obtain ⟨M,⟨g⟩⟩ := h
  exact ⟨M,⟨g.comp f⟩⟩

theorem joint_embedding (ha : InAge A) (hb : InAge B) :
    ∃ (t : ℕ) (E : SimpleGraph (Fin t)), InAge E ∧ t ≤ n + l ∧
      Nonempty (A ↪g E) ∧ Nonempty (B ↪g E) := by
  let a := name ha (Function.Embedding.ofIsEmpty (α := Empty))
  let b := name hb (Function.Embedding.ofIsEmpty (α := Empty))
  obtain ⟨M⟩ := nat_model
  obtain ⟨x,hx⟩ := occurs (G := M.graph) M.satisfies a
  obtain ⟨y,hy⟩ := occurs (G := M.graph) M.satisfies b
  rw [Subsingleton.elim y x] at hy
  obtain ⟨e,⟨u,_,eu⟩,⟨v,_,ev⟩,bound⟩ := finite_amalgam (T := graphTheory)
    (fun _ h => .inl (.inl (.inl h))) a b ⟨Smallness.graphModel M,x,hx,hy⟩
  exact ⟨_,_,diagram_mem e,bound,⟨⟨u,fun {i j} => eu i j⟩⟩,⟨⟨v,fun {i j} => ev i j⟩⟩⟩

/-- The induced adjacency diagram, with all its vertices existentially bound. -/
noncomputable def ageSentence (A : SimpleGraph (Fin n)) : HubFormulas.lang.Sentence :=
  let d : GraphAge.Diagram (Fin n) := ⟨n,A,Function.Embedding.refl _⟩
  Formula.iExs (Fin n) (Formula.relabel Sum.inr d.formula)

theorem ageSentence_iff [Nonempty V] (m : Models G) :
    letI := HubFormulas.model G
    V ⊨ ageSentence A ↔ InAge A := by
  let := HubFormulas.model G
  rw [inAge_iff m]
  simp only [ageSentence,Sentence.Realize,Formula.realize_iExs,Formula.realize_relabel,
    Sum.elim_comp_inr,realize_formula]
  constructor
  · rintro ⟨_,f,_,e⟩
    exact ⟨⟨f,fun {i j} => e i j⟩⟩
  · rintro ⟨f⟩
    exact ⟨f,f.toEmbedding,fun _ => rfl,fun _ _ => f.map_rel_iff⟩

theorem inAge_iff_consequence : InAge A ↔ graphTheory ⊨ᵇ ageSentence A := by
  obtain ⟨M⟩ := nat_model
  let := HubFormulas.model M.graph
  have : ℕ ⊨ graphTheory := M.satisfies
  exact (ageSentence_iff (G := M.graph) M.satisfies).symm.trans
    (graphTheory_isComplete.realize_sentence_iff _ ℕ)

/-- A finite witness B extending the given copy can be embedded into any
larger age member, and that member embedded back while fixing the original copy. -/
def WeakExtension (G : SimpleGraph V) : Prop :=
  ∀ {n} (A : SimpleGraph (Fin n)) (f : A ↪g G),
    ∃ (l : ℕ) (B : SimpleGraph (Fin l)) (i : A ↪g B) (b : B ↪g G),
      (∀ x, b (i x) = f x) ∧
      ∀ {r} (C : SimpleGraph (Fin r)), InAge C → ∀ g : B ↪g C,
        ∃ u : C ↪g G, ∀ x, u (g (i x)) = f x

theorem weak_extension [Nonempty V] (m : Models G) (h : GraphAge.WeaklyHomogeneous G) :
    WeakExtension G := by
  let := HubFormulas.model G
  intro n A f
  obtain ⟨d,⟨b,hb,eb⟩,orbit⟩ := h.diagramOrbits n f f.injective
  have adj (i j) : d.graph.Adj (d.root i) (d.root j) ↔ A.Adj i j := by
    have e := eb (d.root i) (d.root j)
    rw [hb,hb] at e
    exact e.symm.trans f.map_rel_iff
  refine ⟨_,d.graph,⟨d.root,fun {i j} => adj i j⟩,⟨b,fun {i j} => eb i j⟩,hb,?_⟩
  intro r C hc g
  obtain ⟨u⟩ := (inAge_iff m).mp hc
  obtain ⟨σ,e⟩ := orbit (u ∘ g ∘ d.root)
    ⟨(u.comp g).toEmbedding,fun _ => rfl,fun _ _ => (u.comp g).map_rel_iff⟩
  exact ⟨σ.symm.toEmbedding.comp u,fun x => σ.symm_apply_eq.mpr (e x).symm⟩

/-- In T an arbitrary formula isolating the orbit suffices, by positive elimination. -/
theorem weak_of_orbits [Nonempty V] (m : Models G)
    (iso : letI := HubFormulas.model G
           ∀ n (x : Fin n → V), Function.Injective x →
             ∃ φ : HubFormulas.lang.Formula (Fin n), φ.Realize x ∧
               ∀ y : Fin n → V, φ.Realize y → ∃ σ : G ≃g G, ∀ i, σ (x i) = y i) :
    GraphAge.WeaklyHomogeneous G ∧ WeakExtension G := by
  let := HubFormulas.model G
  have : V ⊨ graphTheory := m
  have h : GraphAge.ExistentialOrbits G := by
    intro n x inj
    obtain ⟨φ,hφ,aut⟩ := iso n x inj
    obtain ⟨ψ,_,ex,eq⟩ := graphTheory_positive φ
    exact ⟨ψ,ex,eq.realize_iff.mp hφ,fun y hy => aut y (eq.realize_iff.mpr hy)⟩
  exact ⟨h.weaklyHomogeneous,weak_extension m h.weaklyHomogeneous⟩

end VCSimpler.FO.Auxiliary.AgeProof
