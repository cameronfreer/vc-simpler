module

public import VCSimpler.FO.TriangleEffectiveTestsLiteral
public import VCSimpler.FO.TriangleEffectiveSearchFinite

/-! # An enumerable presentation of the T2 exclusivity axioms -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open Auxiliary.EffectiveAge (conjCode primrec_conjCode closeCode primrec_closeCode)
open Auxiliary.EffectiveTests (symbolArity symbolArity_iff primrec_symbolArity symbol)
open Auxiliary.EffectiveDiagram (Symbol symbolCode)
open Primrec (const fst snd)
open EffectiveSearch (axiomCodes)

variable {n : ℕ}

def centerCode (n i : ℕ) := closeCode 4 (ownerCode (n+4) i n (n+1) (n+2) (n+3))

theorem primrec_centerCode : Primrec₂ centerCode :=
  Primrec.to₂ (primrec_closeCode.comp (const 4)
    (prim_owner (Primrec.nat_add.comp fst (const 4)) snd fst (Primrec.succ.comp fst)
      (Primrec.nat_add.comp fst (const 2)) (Primrec.nat_add.comp fst (const 3))))

theorem codes_center (i : Fin n) :
    Codes n (centerCode n i) (fun _ G v => Owner G (v i)) := by
  let a := Fin.natAdd n (m := 4)
  apply (bind (codes_owner (Fin.castAdd 4 i) (a 0) (a 1) (a 2) (a 3))).congr
  intro V G v
  simp only [a, Fin.append_left, Fin.append_right]
  exact ⟨fun ⟨z,h⟩ => ⟨z 0,z 1,z 2,z 3,h⟩,
    fun ⟨u,w,s,t,h⟩ => ⟨![u,w,s,t],h⟩⟩

def exclusiveCode (s : Symbol) : ℕ :=
  let d := (s, List.range s.1)
  FormulaCode.all^[s.1] (FormulaCode.imp (conjCode s.1 s.1 (centerCode s.1))
    (FormulaCode.iff (literal s.1 true d) (FormulaCode.not (literal s.1 false d))))

theorem primrec_exclusiveCode : Primrec exclusiveCode := by
  have d : Primrec (fun s : Symbol => (s, List.range s.1)) :=
    Primrec.id.pair (Primrec.list_range.comp fst)
  exact Primrec.nat_iterate (h := fun _ => FormulaCode.all) fst
    (FormulaCode.primrec₂_imp.comp
      (primrec_conjCode fst fst (primrec_centerCode.comp (fst.comp fst) snd).to₂)
      (FormulaCode.primrec₂_iff.comp (prim_literal fst (const true) d)
        (FormulaCode.primrec_not.comp (prim_literal fst (const false) d))))
    (FormulaCode.primrec_all.comp snd).to₂

theorem code_alls (φ : GraphValidity.Form n) :
    φ.alls.code = FormulaCode.all^[n] φ.code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BoundedFormula.alls, ih, BoundedFormula.code_all]
    rfl

theorem exclusive_correct (R : Auxiliary.lang.Relations n) :
    ∃ σ : lang.Sentence, σ.code = exclusiveCode (symbolCode ⟨n,R⟩) ∧
      ∀ (V : Type) (G : SimpleGraph V), letI := model G; V ⊨ σ ↔ V ⊨ T2.exclusive R := by
  have hc := codes_conj (centerCode n) (fun i : Fin n => fun _ G v => Owner G (v i))
    codes_center
  have h := hc.imp ((codes_literal R true id).iff (codes_literal R false id).not)
  obtain ⟨φ,c,k⟩ := h
  have eq : List.ofFn (Fin.val ∘ (id : Fin n → Fin n)) = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_range,List.getElem_ofFn]
    rfl
  refine ⟨φ.alls,by rw [code_alls,c,eq]; rfl,?_⟩
  intro V G
  let := model G
  rw [T2.realize_exclusive, Sentence.Realize, BoundedFormula.realize_alls]
  exact forall_congr' (k V G)

/-- The decidable domain of the exclusivity compiler includes the mark symbols. -/
def symbols : Set Symbol := {s | symbolArity s.2.unpair = some s.1}

theorem primrec_symbols : PrimrecPred (· ∈ symbols) :=
  Primrec.eq.comp (primrec_symbolArity.comp (Primrec.unpair.comp snd))
    (Primrec.option_some.comp fst)

theorem mem_symbols {s : Symbol} :
    s ∈ symbols ↔ ∃ n, ∃ R : Auxiliary.lang.Relations n, symbolCode ⟨n,R⟩ = s := by
  change symbolArity s.2.unpair = some s.1 ↔ _
  rw [symbolArity_iff]
  constructor
  · rintro ⟨R,hR⟩
    refine ⟨_,R,Prod.ext rfl ?_⟩
    change Nat.pair (symbol R).1 (symbol R).2 = s.2
    rw [hR,Nat.pair_unpair]
  · rintro ⟨n,R,rfl⟩
    exact ⟨R,(Nat.unpair_pair (symbol R).1 (symbol R).2).symm⟩

def exclusiveTheory : lang.Theory :=
  {σ | σ.code ∈ exclusiveCode '' symbols}

theorem re_exclusiveTheory : REPred (axiomCodes exclusiveTheory) := by
  obtain ⟨d,hd⟩ := primrec_symbols
  have h : REPred (· ∈ symbols) := ComputablePred.to_re ⟨d,hd.to_comp⟩
  apply (primrec_exclusiveCode.to_comp.rePred_mem_image h).of_eq
  intro x
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨n,R,rfl⟩ := mem_symbols.mp hs
    obtain ⟨σ,c,_⟩ := exclusive_correct R
    exact ⟨σ,⟨_,hs,c.symm⟩,c⟩
  · rintro ⟨σ,hσ,rfl⟩
    exact hσ

theorem model_exclusiveTheory_iff {V : Type} (G : SimpleGraph V) :
    letI := model G
    V ⊨ exclusiveTheory ↔ ∀ n, ∀ R : Auxiliary.lang.Relations n, V ⊨ T2.exclusive R := by
  let := model G
  rw [Theory.model_iff]
  constructor
  · intro h n R
    obtain ⟨σ,c,k⟩ := exclusive_correct R
    exact (k V G).mp (h σ ⟨_,mem_symbols.mpr ⟨n,R,rfl⟩,c.symm⟩)
  · rintro h σ ⟨s,hs,e⟩
    obtain ⟨n,R,rfl⟩ := mem_symbols.mp hs
    obtain ⟨ψ,c,k⟩ := exclusive_correct R
    rw [← BoundedFormula.code_injective (c.trans e)]
    exact (k V G).mpr (h n R)


end VCSimpler.FO.TriangleGraph.EffectiveTests
