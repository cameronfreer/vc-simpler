module

public import VCSimpler.FO.AuxiliaryAge

/-! # The graph age with induced graph embeddings and no named vertices -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.AgeProof

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TriangleGraph TriangleGraph.CutLift
open scoped TriangleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

open GraphAge.Diagram

/-- Finite graphs are enumerated on initial segments, with arbitrary embeddings. -/
def InAge (A : SimpleGraph (Fin n)) : Prop :=
  ∃ M : NatModel graphTheory, Nonempty (A ↪g M.graph)

variable {α : Type} [Finite α]
  {A : SimpleGraph (Fin n)}

theorem diagram_mem (d : Age graphTheory α) : InAge d.val.graph := by
  obtain ⟨M⟩ := nat_model
  obtain ⟨_,f,_,e⟩ := occurs (G := M.graph) M.satisfies d
  exact ⟨M,⟨⟨f,fun {i j} => e i j⟩⟩⟩

def name (h : InAge A) (root : α ↪ Fin n) : Age graphTheory α := by
  refine ⟨⟨_,A,root⟩,?_⟩
  obtain ⟨M,⟨f⟩⟩ := h
  let := HubFormulas.model M.graph
  have : ℕ ⊨ graphTheory := M.satisfies
  exact ⟨graphTheory.typeOf (f ∘ root),(mem_types graphTheory _ _).mpr
    ⟨f.toEmbedding,fun _ => rfl,fun _ _ => f.map_rel_iff⟩⟩

theorem inAge_iff [Nonempty V] (m : Models G) : InAge A ↔ Nonempty (A ↪g G) := by
  constructor
  · intro h
    obtain ⟨_,f,_,e⟩ := occurs m (name h (Function.Embedding.refl _))
    exact ⟨⟨f,fun {i j} => e i j⟩⟩
  · rintro ⟨f⟩
    let := HubFormulas.model G
    have : V ⊨ graphTheory := m
    let d : GraphAge.Diagram (Fin n) := ⟨n,A,Function.Embedding.refl _⟩
    have occ : d.Occurs f := ⟨f.toEmbedding,fun _ => rfl,fun _ _ => f.map_rel_iff⟩
    exact diagram_mem ⟨d,graphTheory.typeOf f,(mem_types graphTheory _ _).mpr occ⟩

/-- Weak amalgamation over the original A for any two embeddings of B. -/
theorem wap (h : InAge A) :
    ∃ (l : ℕ) (B : SimpleGraph (Fin l)), InAge B ∧ ∃ i : A ↪g B,
      ∀ {r s} (C : SimpleGraph (Fin r)) (D : SimpleGraph (Fin s)), InAge C → InAge D →
        ∀ (f : B ↪g C) (g : B ↪g D),
          ∃ (t : ℕ) (E : SimpleGraph (Fin t)), InAge E ∧ t ≤ r + s ∧
            ∃ (u : C ↪g E) (v : D ↪g E), ∀ x, u (f (i x)) = v (g (i x)) := by
  obtain ⟨b,⟨i,hi,ei⟩,weak⟩ := weak_amalgamation (name h (Function.Embedding.refl _))
  let j : A ↪g b.val.graph := ⟨i,fun {x y} => ei x y⟩
  refine ⟨_,_,diagram_mem b,j,?_⟩
  intro r s C D hc hd f g
  let c := name hc (i.trans f.toEmbedding)
  let d := name hd (i.trans g.toEmbedding)
  have eq (x) : i x = b.val.root x := hi x
  obtain ⟨e,⟨u,hu,eu⟩,⟨v,hv,ev⟩,bound⟩ := weak c d
    ⟨f.toEmbedding,fun x => congrArg f (eq x).symm,fun _ _ => f.map_rel_iff⟩
    ⟨g.toEmbedding,fun x => congrArg g (eq x).symm,fun _ _ => g.map_rel_iff⟩
  exact ⟨_,_,diagram_mem e,bound,⟨u,fun {x y} => eu x y⟩,⟨v,fun {x y} => ev x y⟩,
    fun x => (hu x).trans (hv x).symm⟩

/-- No enlargement of A is an amalgamation base. The incompatible pair
cannot even be amalgamated in an arbitrary graph model of T. -/
theorem no_cap :
    ∃ (n : ℕ) (A : SimpleGraph (Fin n)), InAge A ∧
      ∀ {l} (B : SimpleGraph (Fin l)), InAge B → (A ↪g B) →
        ∃ (r s : ℕ) (C : SimpleGraph (Fin r)) (D : SimpleGraph (Fin s)), InAge C ∧ InAge D ∧
          ∃ (f : B ↪g C) (g : B ↪g D), ∀ {t} (E : SimpleGraph (Fin t)), InAge E →
            ¬ ∃ (u : C ↪g E) (v : D ↪g E), ∀ x, u (f x) = v (g x) := by
  obtain ⟨a,bad⟩ := no_cofinal_amalgamation
  refine ⟨_,_,diagram_mem a,?_⟩
  intro l B hb i
  let b := name hb (a.val.root.trans i.toEmbedding)
  obtain ⟨c,d,hc,hd,no⟩ := bad b ⟨i.toEmbedding,fun _ => rfl,fun _ _ => i.map_rel_iff⟩
  let f : B ↪g c.val.graph := ⟨c.val.root,fun {x y} => hc x y⟩
  let g : B ↪g d.val.graph := ⟨d.val.root,fun {x y} => hd x y⟩
  refine ⟨_,_,_,_,diagram_mem c,diagram_mem d,f,g,?_⟩
  rintro t E he ⟨u,v,eq⟩
  obtain ⟨M,⟨w⟩⟩ := he
  apply no
  refine ⟨Smallness.graphModel M,w ∘ u ∘ f,?_,?_⟩
  · exact ⟨(w.comp u).toEmbedding,fun _ => rfl,fun _ _ => (w.comp u).map_rel_iff⟩
  · exact ⟨(w.comp v).toEmbedding,fun x => congrArg w (eq x).symm,
      fun _ _ => (w.comp v).map_rel_iff⟩

end VCSimpler.FO.Auxiliary.AgeProof
