module

public import VCSimpler.FO.AuxiliaryEffectiveAgePrime
import Mathlib.Logic.Equiv.Fintype

/-! # Query a prime type by its finite graph witness

The first n vertices of the witness are the named tuple. Querying its
type requires only the witness graph code and the query formula code.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveAge

open FirstOrder FirstOrder.Language EffectiveSearch AgeProof PrimeModel TauCeti
open scoped EffectiveSearch.Graph

variable {n : ℕ} {V : Type} {G : SimpleGraph V}

def witnessSentence (p : ℕ × ℕ) (h : n ≤ p.1) (ψ : Test n) : HubFormulas.lang.Sentence :=
  (matrix p ⊓ BoundedFormula.relabel (fun i => Sum.inr (Fin.castLE h i)) ψ).exs

def witnessCode (p : ℕ × ℕ) (c : ℕ) : ℕ :=
  closeCode p.1 (FormulaCode.inf (matrixCode p) (Binding.bindCode p.1 c))

theorem primrec_witnessCode : Primrec₂ witnessCode :=
  (primrec_closeCode.comp (Primrec.fst.comp .fst)
    (FormulaCode.primrec₂_inf.comp (primrec_matrixCode.comp .fst)
      (Binding.primrec_bindCode.comp (Primrec.fst.comp .fst) .snd))).to₂

theorem code_witnessSentence (p : ℕ × ℕ) (h : n ≤ p.1) (ψ : Test n) :
    (witnessSentence p h ψ).code = witnessCode p ψ.code := by
  rw [witnessSentence, code_exs, BoundedFormula.code_inf, code_matrix,
    Binding.code_bind_prefix, witnessCode]

theorem realize_witnessSentence (G : SimpleGraph V) (p : ℕ × ℕ) (h : n ≤ p.1) (ψ : Test n) :
    letI := HubFormulas.model G
    V ⊨ witnessSentence p h ψ ↔ ∃ f : graph p ↪g G, ψ.Realize (f ∘ Fin.castLE h) := by
  let := HubFormulas.model G
  have eq (v : Fin p.1 → V) :
      (BoundedFormula.relabel (fun i => Sum.inr (Fin.castLE h i)) ψ).Realize
        (default : Empty → V) v ↔ ψ.Realize (v ∘ Fin.castLE h) := by
    rw [BoundedFormula.realize_relabel, Formula.Realize,
      Subsingleton.elim (v ∘ Fin.natAdd p.1 : Fin 0 → V) default]
    rfl
  simp only [witnessSentence, Sentence.Realize, BoundedFormula.realize_exs,
    BoundedFormula.realize_inf, realize_matrix, eq]
  exact ⟨fun ⟨v,⟨inj,adj⟩,r⟩ => ⟨⟨⟨v,inj⟩,fun {i j} => adj i j⟩,r⟩,
    fun ⟨f,r⟩ => ⟨f,⟨f.injective, fun _ _ => f.map_rel_iff⟩,r⟩⟩

/-- Uniform in the witness size, mask and ordinary graph formula code. -/
theorem computable_witness_query (ha : REPred (axiomCodes graphTheory)) :
    ComputablePred fun q : (ℕ × ℕ) × ℕ => consequences graphTheory (witnessCode q.1 q.2) := by
  obtain ⟨d,hd⟩ := GraphValidity.decidable_codes graphTheory_isComplete ha
  exact ⟨fun q => d (witnessCode q.1 q.2), hd.comp primrec_witnessCode.to_comp⟩

/-- An induced graph witness gives a many-one reduction for the whole
type. Reordering the witness puts the original parameters first. -/
theorem prime_witness [Nonempty V] [Countable V] (a : GraphCandidate G)
    (m : Models G) (x : Fin n → V) (inj : Function.Injective x) :
    letI := HubFormulas.model G
    ∃ p : ℕ × ℕ, ∃ h : n ≤ p.1, (∃ f : graph p ↪g G, f ∘ Fin.castLE h = x) ∧
      ∀ ψ : Test n, ψ.Realize x ↔ consequences graphTheory (witnessCode p ψ.code) := by
  classical
  let := HubFormulas.model G
  have : V ⊨ graphTheory := m
  obtain ⟨d,hd⟩ := (GraphAge.weaklyHomogeneous_iff_type_diagrams G graphTheory).mp
    (a.weak_limit m).1 n x inj
  have h : n ≤ d.n := by simpa using Fintype.card_le_of_embedding d.root
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (Fin.castLEEmb h) d.root
    (Fin.castLEEmb h).injective d.root.injective
  have root (i : Fin n) : e (Fin.castLE h i) = d.root i := he i
  let H := d.graph.comap e
  let p := (d.n, mask H)
  have adj (i j : Fin d.n) : (graph p).Adj i j ↔ d.graph.Adj (e i) (e j) := by
    change (graph (d.n, mask H)).Adj i j ↔ _
    rw [graph_mask]
    rfl
  obtain ⟨g,hg,ag⟩ := (hd x).1.mpr rfl
  let f : graph p ↪g G := ⟨e.toEmbedding.trans g, fun {i j} =>
    (ag (e i) (e j)).trans (adj i j).symm⟩
  have fx : f ∘ Fin.castLE h = x := by
    funext i
    change g (e (Fin.castLE h i)) = x i
    rw [root, hg]
  refine ⟨p,h,⟨f,fx⟩,fun ψ => ?_⟩
  rw [← code_witnessSentence p h ψ, consequences_code,
    ← graphTheory_isComplete.realize_sentence_iff _ V, realize_witnessSentence G]
  refine ⟨fun r => ⟨f,fx.symm ▸ r⟩,?_⟩
  rintro ⟨u,r⟩
  have occ : d.Occurs (u ∘ Fin.castLE h) := by
    refine ⟨e.symm.toEmbedding.trans u.toEmbedding,fun i => ?_,fun i j => ?_⟩
    · change u (e.symm (d.root i)) = u (Fin.castLE h i)
      rw [← root, e.symm_apply_apply]
    · change G.Adj (u (e.symm i)) (u (e.symm j)) ↔ _
      rw [u.map_rel_iff, adj, e.apply_symm_apply, e.apply_symm_apply]
  rw [← Theory.CompleteType.formula_mem_typeOf (T := graphTheory), (hd _).1.mp occ]
  exact Theory.CompleteType.formula_mem_typeOf.mpr r

variable (r : Nat.Partrec.Code) (hr : ∀ c, axiomCodes graphTheory c ↔ (r.eval c).Dom)

/-- A single program for all finite diagram witnesses and formulas. -/
def witnessSearch (q : (ℕ × ℕ) × ℕ) : Bool := queryCode r hr (witnessCode q.1 q.2)

theorem computable_witnessSearch : Computable (witnessSearch r hr) :=
  (computable_queryCode r hr).comp primrec_witnessCode.to_comp

theorem prime_witness_search [Nonempty V] [Countable V] (a : GraphCandidate G)
    (m : Models G) (x : Fin n → V) (inj : Function.Injective x) :
    letI := HubFormulas.model G
    letI : V ⊨ graphTheory := m
    ∃ p : ℕ × ℕ, ∃ h : n ≤ p.1, (∃ f : graph p ↪g G, f ∘ Fin.castLE h = x) ∧
      ∀ ψ : Test n, witnessSearch r hr (p,ψ.code) = true ↔
        Formula.equivSentence ψ ∈ graphTheory.typeOf x := by
  let := HubFormulas.model G
  have : V ⊨ graphTheory := m
  obtain ⟨p,h,f,hp⟩ := prime_witness a m x inj
  exact ⟨p,h,f,fun ψ => (queryCode_iff r hr _).trans
    ((hp ψ).symm.trans Theory.CompleteType.formula_mem_typeOf.symm)⟩

end VCSimpler.FO.Auxiliary.EffectiveAge
