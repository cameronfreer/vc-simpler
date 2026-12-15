module

public import VCSimpler.FO.AuxiliaryPrimeEffective
public import VCSimpler.FO.AuxiliaryPositive

/-! # Deciding parameter instances by finite induced subgraphs

For a true formula, an existential equivalent has finitely many witnesses.
Every embedding of an initial segment containing them preserves that instance.
Consequently the opposite answer can be excluded by a single sentence query.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open FirstOrder FirstOrder.Language EffectiveSearch EffectiveAge AgeProof
open scoped EffectiveSearch.Graph

variable {G : SimpleGraph ℕ} {p : Code} {n : ℕ}

/-- The named vertices of the coded graph are the first vertices of G, in order. -/
def Segment (G : SimpleGraph ℕ) (p : Code) : Prop :=
  ∀ i < p.1, ∀ j < p.1, edge p i j = true ↔ G.Adj i j

def Segment.emb (s : Segment G p) : graph p ↪g G :=
  ⟨Fin.valEmbedding, fun {i j} => (s i i.isLt j j.isLt).symm.trans (edge_iff p i j)⟩

theorem segment_exists (G : SimpleGraph ℕ) (k : ℕ) : ∃ b, Segment G (k,b) := by
  classical
  let H := G.comap (Fin.val : Fin k → ℕ)
  refine ⟨mask H, fun i hi j hj => ?_⟩
  rw [edge_iff (k,mask H) ⟨i,hi⟩ ⟨j,hj⟩, graph_mask]
  rfl

private def asEmbedding (f : graph p ↪g G) :
    letI := HubFormulas.model (graph p)
    letI := HubFormulas.model G
    Fin p.1 ↪[HubFormulas.lang] ℕ := by
  let := HubFormulas.model (graph p)
  let := HubFormulas.model G
  refine { toEmbedding := f.toEmbedding, map_fun' := fun {_} a => (nomatch a), map_rel' := ?_ }
  intro k R x
  cases R
  exact f.map_rel_iff

/-- The segment may depend on the formula as well as on the names. -/
theorem segment_of_realize (m : Models G) (ψ : Test n) :
    letI := HubFormulas.model G
    ψ.Realize Fin.val → ∃ p, Segment G p ∧ ∃ h : n ≤ p.1,
      ∀ f : graph p ↪g G, ψ.Realize (f ∘ Fin.castLE h) := by
  let := HubFormulas.model G
  have : ℕ ⊨ graphTheory := m
  obtain ⟨k,χ,_,qf,eq⟩ := graphTheory_positive_matrix ψ
  intro yes
  obtain ⟨w,hw⟩ := BoundedFormula.realize_exs.mp (eq.realize_iff.mp yes)
  obtain ⟨b,hb⟩ := (Set.finite_range w).bddAbove
  let l := max n (b + 1)
  obtain ⟨a,s⟩ := segment_exists G l
  let p : Code := (l,a)
  have h : n ≤ p.1 := le_max_left _ _
  let u : Fin k → Fin p.1 := fun i =>
    ⟨w i, (Nat.lt_succ_of_le (hb (Set.mem_range_self i))).trans_le (le_max_right _ _)⟩
  let := HubFormulas.model (graph p)
  have small : χ.Realize (Fin.castLE h) u :=
    (qf.realize_embedding (asEmbedding s.emb) (v := Fin.castLE h) (xs := u)).mp hw
  refine ⟨p,s,h,fun f => eq.realize_iff.mpr (BoundedFormula.realize_exs.mpr ⟨f ∘ u,?_⟩)⟩
  exact (qf.realize_embedding (asEmbedding f) (v := Fin.castLE h) (xs := u)).mpr small

/-- A finite induced diagram is incompatible with the requested instance. -/
def Excludes (G : SimpleGraph ℕ) (n c : ℕ) : Prop :=
  ∃ p : Code, n ≤ p.1 ∧ Segment G p ∧ ¬ consequences graphTheory (witnessCode p c)

theorem excludes_iff (m : Models G) (ψ : Test n) :
    letI := HubFormulas.model G
    Excludes G n ψ.code ↔ ¬ ψ.Realize Fin.val := by
  let := HubFormulas.model G
  have : ℕ ⊨ graphTheory := m
  have query (p : Code) (h : n ≤ p.1) :
      consequences graphTheory (witnessCode p ψ.code) ↔
        ∃ f : graph p ↪g G, ψ.Realize (f ∘ Fin.castLE h) := by
    rw [← code_witnessSentence p h ψ, consequences_code,
      ← graphTheory_isComplete.realize_sentence_iff _ ℕ, realize_witnessSentence G]
  constructor
  · rintro ⟨p,h,s,no⟩ yes
    exact no ((query p h).mpr ⟨s.emb,yes⟩)
  · intro no
    obtain ⟨p,s,h,all⟩ := segment_of_realize m ψ.not (Formula.realize_not.mpr no)
    refine ⟨p,h,s,fun yes => ?_⟩
    obtain ⟨f,hf⟩ := (query p h).mp yes
    exact Formula.realize_not.mp (all f) hf

end VCSimpler.FO.Auxiliary.PrimeEffective
