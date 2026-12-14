module

public import VCSimpler.FO.AuxiliaryPrimeEffective

/-! # From enumerable orbit formulas to finite weak amalgamation bases

An enumeration of sound orbit formulas need only meet each finite
induced graph. The age decision and formula searches then turn it
into an enumerable family of finite graph witnesses.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open FirstOrder FirstOrder.Language EffectiveSearch EffectiveAge AgeProof PrimeModel
open scoped EffectiveSearch.Graph

variable {G : SimpleGraph ℕ} {p q : Code}

/-- It suffices to enumerate formulas with a single orbit of solutions
which collectively meet every adjacency diagram. No completeness test
on arbitrary formulas is part of this input. -/
def OrbitFamily (G : SimpleGraph ℕ) : Prop :=
  letI := HubFormulas.model G
  ∃ R : ℕ × ℕ → Prop, REPred R ∧
    (∀ n c, R (n,c) → ∃ φ : Test n, φ.code = c ∧
      ∀ x y : Fin n → ℕ, φ.Realize x → φ.Realize y → ∃ σ : G ≃g G, ∀ i, σ (x i) = y i) ∧
    ∀ p : Code, Valid p → ∃ (φ : Test p.1) (f : graph p ↪g G),
      R (p.1,φ.code) ∧ φ.Realize f

/-- No copy of the finite graph falsifies the formula on its prefix. -/
def Forces (q : Code) (c : ℕ) : Prop :=
  ¬ consequences graphTheory (witnessCode q (TauCeti.FormulaCode.not c))

theorem forces_iff (m : Models G) {n : ℕ} (h : n ≤ q.1) (φ : Test n) :
    letI := HubFormulas.model G
    Forces q φ.code ↔ ∀ f : graph q ↪g G, φ.Realize (f ∘ Fin.castLE h) := by
  let := HubFormulas.model G
  have : ℕ ⊨ graphTheory := m
  rw [Forces,← BoundedFormula.code_not,← code_witnessSentence q h φ.not,
    consequences_code,← graphTheory_isComplete.realize_sentence_iff _ ℕ,
    realize_witnessSentence G]
  simp only [Formula.realize_not,not_exists,not_not]

theorem computable_forces (ha : REPred (consequences graphTheory)) :
    ComputablePred fun z : Code × ℕ => Forces z.1 z.2 :=
  (preimage (computable_queries ha) (Computable.fst.pair
    (TauCeti.FormulaCode.primrec_not.to_comp.comp .snd))).not

/-- An orbit diagram containing a specific copy and one fresh vertex
forces any given true formula on the old tuple. -/
theorem forces_extension (m : Models G) (weak : GraphAge.WeaklyHomogeneous G)
    (f : graph p ↪g G) (φ : Test p.1) :
    letI := HubFormulas.model G
    φ.Realize f → ∃ q, Initial p q ∧ p.1 < q.1 ∧ Valid q ∧ Forces q φ.code := by
  let := HubFormulas.model G
  intro yes
  obtain ⟨q,h,lt,v,orbit⟩ := strict_cover weak m f
  refine ⟨q,h,lt,v,(forces_iff m h.1 φ).mpr fun g => ?_⟩
  obtain ⟨σ,old⟩ := orbit g
  let e : ℕ ≃[HubFormulas.lang] ℕ := {
    toEquiv := σ.toEquiv
    map_fun' := fun {_} a => nomatch a
    map_rel' := by intro k R v; cases R; exact σ.map_rel_iff }
  have agree : e ∘ (g ∘ Fin.castLE h.1) = f := funext old
  apply (StrongHomClass.realize_formula e φ (v := g ∘ Fin.castLE h.1)).mp
  rwa [agree]

private theorem re_certificates (ha : REPred (consequences graphTheory))
    {R : ℕ × ℕ → Prop} (re : REPred R) :
    REPred fun z : Code × Code =>
      Initial z.1 z.2 ∧ z.1.1 < z.2.1 ∧ Valid z.2 ∧ ∃ c, R (z.1.1,c) ∧ Forces z.2 c := by
  have age : ComputablePred Valid := computable_of_re ha
  apply REPred.and
  · exact (PrimrecPred.computablePred primrec_initial).to_re
  apply REPred.and
  · exact (Primrec.nat_lt.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).computablePred.to_re
  apply REPred.and
  · exact (preimage age .snd).to_re
  have hr : REPred fun z : (Code × Code) × ℕ => R (z.1.1.1,z.2) := by
    have comp : Computable fun z : (Code × Code) × ℕ => (z.1.1.1,z.2) :=
      (Computable.fst.comp (Computable.fst.comp .fst)).pair .snd
    exact re.comp comp
  have hf : ComputablePred fun z : (Code × Code) × ℕ => Forces z.1.2 z.2 :=
    preimage (computable_forces ha) ((Computable.snd.comp .fst).pair .snd)
  exact REPred.exists (hr.and hf.to_re)

/-- The conversion uses only the numerical enumeration of formulas
and the decision procedure for the graph theory. -/
theorem OrbitFamily.enumerableBases (family : OrbitFamily G) (m : Models G)
    (weak : GraphAge.WeaklyHomogeneous G) (ha : REPred (consequences graphTheory)) :
    EnumerableBases := by
  let := HubFormulas.model G
  obtain ⟨R,re,sound,dense⟩ := family
  apply (supply_iff m weak).mp
  refine ⟨_,re_certificates ha re,?_,?_⟩
  · intro p hp
    obtain ⟨φ,f,mem,yes⟩ := dense p hp
    obtain ⟨q,h,lt,v,ok⟩ := forces_extension m weak f φ yes
    exact ⟨q,h,lt,v,φ.code,mem,ok⟩
  · rintro p q _ ⟨h,lt,v,c,mem,ok⟩
    obtain ⟨φ,eq,orbit⟩ := sound _ _ mem
    have all := (forces_iff m h.1 φ).mp (eq.symm ▸ ok)
    refine ⟨h,lt,v,fun f g => ?_⟩
    obtain ⟨σ,hs⟩ := orbit _ _ (all f) (all g)
    exact ⟨σ,fun i hi => hs ⟨i,hi⟩⟩

end VCSimpler.FO.Auxiliary.PrimeEffective
