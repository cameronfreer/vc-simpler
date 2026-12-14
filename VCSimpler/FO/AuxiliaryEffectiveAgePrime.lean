module

public import VCSimpler.FO.AuxiliaryEffectiveAge
public import VCSimpler.FO.AuxiliaryEffectiveAgeBind
public import VCSimpler.FO.AuxiliaryWeakLimit

/-! # Querying an isolated tuple type in the prime graph model

Given an isolating formula, truth at the tuple reduces to the existential
closure of its conjunction with the query. The numerical reduction is
uniform in the tuple length and both ordinary free-variable formula codes.
The orbit theorem supplies an isolator separately for each tuple.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveAge

open FirstOrder FirstOrder.Language EffectiveSearch AgeProof PrimeModel TauCeti
open scoped EffectiveSearch.Graph

variable {n : ℕ} {V : Type} {G : SimpleGraph V}

abbrev Test (n : ℕ) := HubFormulas.lang.Formula (Fin n)

def typeSentence (φ ψ : Test n) : HubFormulas.lang.Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) (φ ⊓ ψ)).exs

def typeCode (p : ℕ × ℕ × ℕ) : ℕ :=
  closeCode p.1 (Binding.bindCode p.1 (FormulaCode.inf p.2.1 p.2.2))

theorem code_typeSentence (φ ψ : Test n) :
    (typeSentence φ ψ).code = typeCode (n, φ.code, ψ.code) := by
  unfold typeSentence typeCode
  rw [code_exs, Binding.code_bind, BoundedFormula.code_inf]
  rfl

theorem primrec_typeCode : Primrec typeCode :=
  primrec_closeCode.comp .fst (Binding.primrec_bindCode.comp .fst
    (FormulaCode.primrec₂_inf.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)))

theorem realize_typeSentence (G : SimpleGraph V) (φ ψ : Test n) :
    letI := HubFormulas.model G
    V ⊨ typeSentence φ ψ ↔ ∃ y : Fin n → V, φ.Realize y ∧ ψ.Realize y := by
  let := HubFormulas.model G
  rw [typeSentence, Sentence.Realize, BoundedFormula.realize_exs]
  exact exists_congr fun _ => (Formula.realize_relabel_sumInr _).trans Formula.realize_inf

/-- Only isolation inside this one model is needed. -/
def Isolates (G : SimpleGraph V) (x : Fin n → V) (φ : Test n) : Prop :=
  letI := HubFormulas.model G
  φ.Realize x ∧ ∀ y : Fin n → V, φ.Realize y → ∀ ψ : Test n, ψ.Realize y → ψ.Realize x

theorem type_reduction [Nonempty V] (m : Models G) {x : Fin n → V} {φ : Test n}
    (h : Isolates G x φ) (ψ : Test n) :
    letI := HubFormulas.model G
    ψ.Realize x ↔ consequences graphTheory (typeCode (n, φ.code, ψ.code)) := by
  let := HubFormulas.model G
  have : V ⊨ graphTheory := m
  rw [← code_typeSentence, consequences_code, ← graphTheory_isComplete.realize_sentence_iff _ V,
    realize_typeSentence G]
  exact ⟨fun hy => ⟨x,h.1,hy⟩, fun ⟨y,hy,r⟩ => h.2 y hy ψ r⟩

/-- A primitive recursive code map works simultaneously for all isolators. -/
theorem computable_type_query (h : ComputablePred (consequences graphTheory)) :
    ComputablePred fun p => consequences graphTheory (typeCode p) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨fun p => d (typeCode p), hd.comp primrec_typeCode.to_comp⟩

theorem prime_isolator [Countable V] (a : GraphCandidate G) (m : Models G)
    (x : Fin n → V) : ∃ φ : Test n, Isolates G x φ := by
  let := HubFormulas.model G
  obtain ⟨φ,hφ,orbit⟩ := a.orbit_formula m x
  refine ⟨φ,hφ,?_⟩
  intro y hy ψ r
  obtain ⟨σ,hσ⟩ := orbit y hy
  let e : V ≃[HubFormulas.lang] V := {
    toEquiv := σ.toEquiv
    map_fun' := fun {_} f => nomatch f
    map_rel' := by intro k R v; cases R; exact σ.map_rel_iff }
  exact (StrongHomClass.realize_formula e ψ (v := x)).mp
    ((show e ∘ x = y from funext hσ).symm ▸ r)

/-- A program for every finite tuple, including tuples with repetitions.
The specification applies to genuine query codes in the indicated arity. -/
theorem computable_prime_type [Nonempty V] [Countable V] (a : GraphCandidate G)
    (m : Models G) (h : ComputablePred (consequences graphTheory)) (x : Fin n → V) :
    letI := HubFormulas.model G
    ∃ f : ℕ → Bool, Computable f ∧ ∀ ψ : Test n, f ψ.code = true ↔ ψ.Realize x := by
  let := HubFormulas.model G
  obtain ⟨φ,hφ⟩ := prime_isolator a m x
  obtain ⟨f,hf,he⟩ := ComputablePred.computable_iff.mp (computable_type_query h)
  refine ⟨fun c => f (n,φ.code,c),
    hf.comp ((Computable.const n).pair ((Computable.const φ.code).pair .id)), ?_⟩
  intro ψ
  rw [type_reduction m hφ]
  exact (iff_of_eq (congrFun he (n,φ.code,ψ.code))).symm

/-- The tuple type on any computably indexed family of formulas. -/
theorem computable_prime_family [Nonempty V] [Countable V] (a : GraphCandidate G)
    (m : Models G) (ha : REPred (axiomCodes graphTheory)) (x : Fin n → V)
    {α : Type} [Primcodable α] (ψ : α → Test n) (hψ : Computable fun i => (ψ i).code) :
    letI := HubFormulas.model G
    ComputablePred fun i => (ψ i).Realize x := by
  let := HubFormulas.model G
  obtain ⟨f,hf,he⟩ := computable_prime_type a m
    (GraphValidity.decidable_codes graphTheory_isComplete ha) x
  exact ComputablePred.computable_iff.mpr
    ⟨_,hf.comp hψ, funext fun i => propext (he (ψ i)).symm⟩

variable (r : Nat.Partrec.Code) (hr : ∀ c, axiomCodes graphTheory c ↔ (r.eval c).Dom)

/-- Numerical inputs are the arity, the isolator code and the query code. -/
def typeSearch (p : ℕ × ℕ × ℕ) : Bool := queryCode r hr (typeCode p)

theorem computable_typeSearch : Computable (typeSearch r hr) :=
  (computable_queryCode r hr).comp primrec_typeCode.to_comp

/-- With a supplied isolator the search decides membership in the complete type. -/
theorem typeSearch_iff [Nonempty V] (m : Models G) {x : Fin n → V} {φ : Test n}
    (h : Isolates G x φ) (ψ : Test n) :
    letI := HubFormulas.model G
    letI : V ⊨ graphTheory := m
    typeSearch r hr (n,φ.code,ψ.code) = true ↔
      Formula.equivSentence ψ ∈ graphTheory.typeOf x := by
  let := HubFormulas.model G
  have : V ⊨ graphTheory := m
  exact (queryCode_iff r hr _).trans
    ((type_reduction m h ψ).symm.trans Theory.CompleteType.formula_mem_typeOf.symm)

end VCSimpler.FO.Auxiliary.EffectiveAge
