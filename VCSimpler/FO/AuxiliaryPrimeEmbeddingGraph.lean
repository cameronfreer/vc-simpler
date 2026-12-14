module

public import VCSimpler.FO.AuxiliaryPrimeEmbedding
public import VCSimpler.FO.AuxiliaryPrimeModelGraph
public import VCSimpler.FO.AuxiliaryCutTips

/-! # The prime model of the graph theory

A prescribed embedding of the decoded structures can be lifted by
successively matching pairs of tips. Only the source is countable.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language

namespace TriangleGraph

open CutLift

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A total assignment of centers compatible with the tests, together
with any finite matching of tips over it, extends to an induced embedding. -/
theorem CutLift.Tips.extend_embedding [Countable V]
    {P : Tests V} {Q : Tests W} {R : Center G → Center H → Prop}
    (t : Tips R) (l : Laws G) (m : Laws H) (s : Sound G P) (u : T3 H Q)
    (he : Compatible P Q R) (total : ∀ a, ∃ b, R a b) :
    ∃ f : G ↪g H, ∀ x y, t.combined x y → f x = y := by
  obtain ⟨f,hf⟩ := Auxiliary.PrimeEmbedding.limit t Tips.combined (by
    intro z x
    obtain ⟨a,req⟩ := z.request l m s u x
    exact req le_rfl he (total a))
  have pair (x y : V) : (x = y ↔ f x = f y) ∧ (G.Adj x y ↔ H.Adj (f x) (f y)) := by
    obtain ⟨z,_,hz⟩ := hf ![x,y]
    exact z.atomic l m he (hz 0) (hz 1)
  refine ⟨{ toFun := f, inj' := fun x y => (pair x y).1.mpr,
            map_rel_iff' := fun {x y} => (pair x y).2.symm },?_⟩
  intro x y xy
  obtain ⟨z,le,hz⟩ := hf ![x]
  exact (z.atomic l m he (hz 0) (le _ _ xy)).1.mp rfl

variable {L : Language.{0,0}} [∀ n, Encodable (L.Relations n)]

theorem reports_embedding {X Y : Type} [L.Structure X] [L.Structure Y]
    (e : X ↪[L] Y) (k) (c : Fin k → X) :
    reports L X k c ↔ reports L Y k (e ∘ c) := by
  have step (a : TestIndices.Atom L) (h : a.size = k) :=
    e.map_rel a.symbol (a.pattern.expand (c ∘ Fin.castLE (a.arity_le_size.trans_eq h)))
  exact ⟨fun x a h => (step a h).trans (x a h),fun y a h => (step a h).symm.trans (y a h)⟩

/-- Lift an embedding of centers without requiring it to be onto. -/
theorem Presents.lift_embedding [Countable V]
    [L.Structure (Center G)] [L.Structure (Center H)]
    (p : Presents G Subtype.val (reports L (Center G)))
    (q : Presents H Subtype.val (reports L (Center H))) (e : Center G ↪[L] Center H) :
    ∃ f : G ↪g H, ∀ x : Center G, f x.val = (e x).val := by
  let R : Center G → Center H → Prop := fun x y => e x = y
  have he : Compatible (onCenters Subtype.val (reports L (Center G)))
      (onCenters Subtype.val (reports L (Center H))) R := by
    refine ⟨?_,?_⟩
    · rintro a b c d (rfl : e a = b) (rfl : e c = d)
      exact e.injective.eq_iff.symm
    · intro k a b r
      have eq : e ∘ a = b := funext r
      rw [← eq,onCenters_iff Subtype.val_injective,onCenters_iff Subtype.val_injective]
      exact reports_embedding e k a
  obtain ⟨f,hf⟩ := (Tips.empty R).extend_embedding p.laws q.laws p.sound q.ext he
    (fun a => ⟨e a,rfl⟩)
  exact ⟨f,fun a => hf _ _ (.inl ⟨a,e a,rfl,rfl,rfl⟩)⟩

end TriangleGraph

namespace Auxiliary.PrimeModel

open TriangleGraph (Owner NatModel)
open scoped TriangleGraph

variable {V W : Type} [Countable V] {G : SimpleGraph V}

/-- An induced embedding into any concrete graph model of T. -/
theorem GraphCandidate.embedding (a : GraphCandidate G)
    (g : letI := HubFormulas.model G; V ⊨ graphTheory) (H : SimpleGraph W)
    (h : letI := HubFormulas.model H; W ⊨ graphTheory) : Nonempty (G ↪g H) := by
  let := TriangleGraph.T2.decode lang G
  let := TriangleGraph.T2.decode lang H
  obtain ⟨_,p⟩ := TriangleGraph.decode_model theory G g
  obtain ⟨b,q⟩ := TriangleGraph.decode_model theory H h
  change Candidate {x // Owner G x} at a
  obtain ⟨e⟩ := a.embedding ((model_iff _).mp b)
  obtain ⟨f,_⟩ := p.lift_embedding q e
  exact ⟨f⟩

/-- Primeness in the first-order language of adjacency. The target is
an arbitrary model of the theory and need not be presented as a graph. -/
theorem GraphCandidate.prime (a : GraphCandidate G)
    (g : letI := HubFormulas.model G; V ⊨ graphTheory)
    {Y : Type*} [HubFormulas.lang.Structure Y] (h : Y ⊨ graphTheory) :
    letI := HubFormulas.model G
    Nonempty (V ↪ₑ[HubFormulas.lang] Y) := by
  let := HubFormulas.model G
  have : Countable HubFormulas.lang.Symbols := by
    unfold Language.Symbols
    have : ∀ n, Countable (HubFormulas.lang.Functions n) :=
      fun _ => inferInstanceAs (Countable Empty)
    infer_instance
  obtain ⟨X,I,_,⟨j⟩⟩ := PrimeEmbedding.countable_part HubFormulas.lang Y
  have hx := (j.theory_model_iff graphTheory).mpr h
  obtain ⟨H,eq,_⟩ := TriangleGraph.models_are_graphs theory X hx
  subst I
  let := HubFormulas.model H
  obtain ⟨f⟩ := a.embedding g H hx
  obtain ⟨e,_⟩ := elementary_of_hom G H f.toHom g hx
  exact ⟨j.comp e⟩

/-- Any countable graph presenting the given auxiliary candidate
is a model of T and embeds elementarily into every model of T. -/
theorem Candidate.presentation_prime {M : Type} [lang.Structure M] (a : Candidate M)
    {u : M → V} (p : TriangleGraph.Presents G u (TriangleGraph.reports lang M)) :
    letI := HubFormulas.model G
    V ⊨ graphTheory ∧ ∀ (Y : Type*) [HubFormulas.lang.Structure Y], Y ⊨ graphTheory →
      Nonempty (V ↪ₑ[HubFormulas.lang] Y) := by
  have hm : M ⊨ theory := (model_iff _).mpr a.choose
  have := infinite M hm
  let := HubFormulas.model G
  have g : V ⊨ graphTheory := (p.model_iff theory).mpr hm
  let := TriangleGraph.T2.decode lang G
  obtain ⟨e⟩ := present_iso p
  have b : GraphCandidate G := a.map e ((model_iff _).mp
    (TriangleGraph.decode_model theory G g).1)
  exact ⟨g,fun _ _ h => b.prime g h⟩

universe u

/-- The countable graph provided by the prime-model construction
embeds elementarily into every model of T. -/
theorem exists_prime :
    ∃ G : NatModel graphTheory, GraphCandidate G.graph ∧
      letI := HubFormulas.model G.graph
      ∀ (Y : Type u) [HubFormulas.lang.Structure Y], Y ⊨ graphTheory →
        Nonempty (ℕ ↪ₑ[HubFormulas.lang] Y) := by
  obtain ⟨G,a⟩ := exists_graph
  exact ⟨G,a,fun _ _ h => a.prime G.satisfies h⟩

end Auxiliary.PrimeModel

end VCSimpler.FO
