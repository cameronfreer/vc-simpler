module

public import VCSimpler.FO.AuxiliaryElementarySearch
public import VCSimpler.FO.AuxiliaryComputability

/-! # Computable elementary diagrams of arbitrary computable models of the graph theory

We run the finite exclusion searches for the formula and for its negation.
A syntax check handles malformed codes independently of the graph index.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open FirstOrder FirstOrder.Language AgeProof GraphValidity
open EffectivePositive.Unbind (code prim_code)
open scoped EffectiveSearch.Graph

variable {ι : Type*} [Primcodable ι] {G : ι → SimpleGraph ℕ}

private theorem computable_syntax :
    ComputablePred fun z : ι × ℕ × ℕ => ∃ φ : Form z.2.1, φ.code = z.2.2 := by
  have ok : PrimrecPred fun z : ι × ℕ × ℕ =>
      Good z.2.2 ∧ arity z.2.2 = z.2.1 :=
    (EffectivePositive.prim_good.comp (Primrec.snd.comp .snd)).and
      (Primrec.eq.comp (prim_arity.comp (Primrec.snd.comp .snd)) (Primrec.fst.comp .snd))
  apply ok.computablePred.of_eq
  rintro ⟨i,n,c⟩
  dsimp only
  constructor
  · rintro ⟨⟨k,φ,rfl⟩,h⟩
    change arity φ.code = n at h
    rw [arity_code] at h
    subst n
    exact ⟨φ,rfl⟩
  · rintro ⟨φ,rfl⟩
    exact ⟨⟨_,φ,rfl⟩,arity_code φ⟩

open Computable in
/-- One program takes a graph index, the number of named parameters and a bounded
formula code. The first n vertices supply its n bound variable slots. -/
theorem computable_bounded_family (models : ∀ i, Models (G i))
    (adj : ComputablePred fun z : ι × ℕ × ℕ => (G z.1).Adj z.2.1 z.2.2) :
    ∃ d : ι × ℕ × ℕ → Bool, Computable d ∧
      ∀ i n (φ : Form n),
        letI := HubFormulas.model (G i)
        d (i,n,φ.code) = true ↔ φ.Realize default Fin.val := by
  have no : REPred fun z : ι × ℕ × ℕ => Excludes (G z.1) z.2.1 (code z.2.1 z.2.2) :=
    (re_excludes graphTheory_re adj).comp
      (fst.pair ((fst.comp snd).pair (prim_code.to_comp.comp (fst.comp snd) (snd.comp snd))))
  have yes : REPred fun z : ι × ℕ × ℕ =>
      Excludes (G z.1) z.2.1 (code z.2.1 (TauCeti.FormulaCode.not z.2.2)) :=
    no.comp (fst.pair ((fst.comp snd).pair
      (TauCeti.FormulaCode.primrec_not.to_comp.comp (snd.comp snd))))
  have ok := computable_syntax (ι := ι)
  have dec : ComputablePred fun z : ι × ℕ × ℕ =>
      (∃ φ : Form z.2.1, φ.code = z.2.2) ∧
        Excludes (G z.1) z.2.1 (code z.2.1 (TauCeti.FormulaCode.not z.2.2)) := by
    refine ComputablePred.computable_iff_re_compl_re'.mpr
      ⟨ok.to_re.and yes,(ok.not.to_re.or no).of_eq ?_⟩
    rintro ⟨i,n,c⟩
    let := HubFormulas.model (G i)
    by_cases hc : ∃ φ : Form n, φ.code = c
    · obtain ⟨φ,rfl⟩ := hc
      have h : ∃ ψ : Form n, ψ.code = φ.code := ⟨φ,rfl⟩
      simp only [h, not_true_eq_false, false_or, true_and, ← BoundedFormula.code_not,
        excludes_iff_bounded (models i), BoundedFormula.realize_not, not_not]
    · simp [hc]
  obtain ⟨d,hd,ed⟩ := ComputablePred.computable_iff.mp dec
  refine ⟨d,hd,fun i n φ => ?_⟩
  let := HubFormulas.model (G i)
  refine (iff_of_eq (congrFun ed (i,n,φ.code))).symm.trans ?_
  have h : ∃ ψ : Form n, ψ.code = φ.code := ⟨φ,rfl⟩
  simp only [h, true_and, ← BoundedFormula.code_not, excludes_iff_bounded (models i),
    BoundedFormula.realize_not, not_not]

/-- The set of true formula codes, with ill-formed codes and wrong arities excluded. -/
theorem computable_diagramCodes (models : ∀ i, Models (G i))
    (adj : ComputablePred fun z : ι × ℕ × ℕ => (G z.1).Adj z.2.1 z.2.2) :
    ComputablePred fun p : ι × ℕ × ℕ => letI := HubFormulas.model (G p.1)
      ∃ φ : Form p.2.1, φ.code = p.2.2 ∧ φ.Realize default Fin.val := by
  obtain ⟨d,hd,ok⟩ := computable_bounded_family models adj
  have yes : ComputablePred (fun p => d p = true) := ComputablePred.computable_iff.mpr ⟨_,hd,rfl⟩
  apply ((computable_syntax (ι := ι)).and yes).of_eq
  rintro ⟨i,n,x⟩
  dsimp only
  constructor
  · rintro ⟨⟨φ,rfl⟩,h⟩
    exact ⟨φ,rfl,(ok i n φ).mp h⟩
  · rintro ⟨φ,rfl,h⟩
    exact ⟨⟨φ,rfl⟩,(ok i n φ).mpr h⟩

/-- The same uniform decision procedure on ordinary free-variable formula codes. -/
theorem elementaryDiagram_family (models : ∀ i, Models (G i))
    (adj : ComputablePred fun z : ι × ℕ × ℕ => (G z.1).Adj z.2.1 z.2.2) :
    ∃ d : ι × ℕ × ℕ → Bool, Computable d ∧
      ∀ i n (ψ : EffectiveAge.Test n),
        letI := HubFormulas.model (G i)
        d (i,n,ψ.code) = true ↔ ψ.Realize Fin.val := by
  obtain ⟨d,hd,ed⟩ := computable_bounded_family models adj
  let bind (z : ι × ℕ × ℕ) := (z.1,z.2.1,EffectiveAge.Binding.bindCode z.2.1 z.2.2)
  have cb : Computable bind := Computable.fst.pair ((Computable.fst.comp .snd).pair
    (EffectiveAge.Binding.primrec_bindCode.to_comp.comp (Computable.fst.comp .snd)
      (Computable.snd.comp .snd)))
  refine ⟨d ∘ bind,hd.comp cb,fun i n ψ => ?_⟩
  let := HubFormulas.model (G i)
  simp only [Function.comp_apply, bind, ← EffectiveAge.Binding.code_bind, ed,
    Formula.realize_relabel_sumInr]

/-- Computable adjacency suffices for the full elementary diagram of any model on ℕ. -/
theorem elementaryDiagram {H : SimpleGraph ℕ} (m : Models H) (adj : ComputableAdjacency H) :
    ElementaryDiagram H := by
  obtain ⟨d,hd,ed⟩ := elementaryDiagram_family (ι := Unit) (G := fun _ => H)
    (fun _ => m) (preimage adj .snd)
  exact ⟨fun z => d ((),z),hd.comp ((Computable.const ()).pair .id),ed ()⟩

end VCSimpler.FO.Auxiliary.PrimeEffective
