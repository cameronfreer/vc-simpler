module

public import VCSimpler.FO.TriangleEffectiveTestsProgram

/-! # Coverage of the simultaneous syntax enumeration -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open scoped Auxiliary.EffectiveDiagram
open Auxiliary.EffectiveDiagram (Symbol symbolCode Form tuples mem_tuples primrec_tuples
  relCode primrec_relCode)
open Primrec (fst snd const)
namespace Translate

open Auxiliary.EffectiveDiagram (code_rel)

private theorem term {n : ℕ} (t : Auxiliary.lang.Term (Empty ⊕ Fin n)) :
    ∃ i, t = Auxiliary.EffectiveDiagram.slot i := by
  cases t with
  | var i => cases i with
    | inl x => exact x.elim
    | inr i => exact ⟨i,rfl⟩
  | func f _ => exact nomatch f

theorem compile {n : ℕ} (φ : Form n) :
    ∃ (p : Program) (c : ℕ), ∀ s, p.foldr step s = (n,φ.code,c) :: s := by
  induction φ with
  | @falsum n =>
    refine ⟨[(0,n,(0,0),[])],FormulaCode.bot n, fun s => ?_⟩
    change _ = (n,(⊥ : Form n).code,_) :: s
    simp [step,leaf,zero,BoundedFormula.code_bot]
  | @equal n a b =>
    obtain ⟨i,rfl⟩ := term a
    obtain ⟨j,rfl⟩ := term b
    have eq : (BoundedFormula.equal (Auxiliary.EffectiveDiagram.slot i)
        (Auxiliary.EffectiveDiagram.slot j) : Form n).code = GraphValidity.equalCode n i j := by
      rw [BoundedFormula.code_def]
      rfl
    exact ⟨[(1,n,(i,j),[])],GraphValidity.equalCode n i j,fun s => by simp [step,leaf,eq]⟩
  | @rel n k R ts =>
    choose a ha using fun i => term (ts i)
    have e : ts = Auxiliary.EffectiveDiagram.slot ∘ a := funext ha
    subst ts
    let r := symbolCode ⟨k,R⟩
    let x := List.ofFn (Fin.val ∘ a)
    have hr : Auxiliary.EffectiveTests.symbolArity r.2.unpair = some r.1 :=
      mem_symbols.mpr ⟨k,R,rfl⟩
    have hx : x ∈ tuples n r.1 := by
      refine mem_tuples.mpr ⟨List.length_ofFn,?_⟩
      intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact (a j).isLt
    refine ⟨[(2,n,r,x)],literal n true (r,x),fun s => ?_⟩
    rw [code_rel]
    simp [step,leaf,hr,hx]
    rfl
  | @imp n φ ψ ih ik =>
    obtain ⟨p,c,h⟩ := ih
    obtain ⟨q,d,k⟩ := ik
    exact ⟨(3,n,(0,0),[]) :: (p ++ q),FormulaCode.imp c d,fun s => by
      simp only [List.foldr_cons,List.foldr_append,h,k,BoundedFormula.code_imp]
      simp [step,combine,peek]⟩
  | @all n φ ih =>
    obtain ⟨p,c,h⟩ := ih
    exact ⟨(4,n,(0,0),[]) :: p,FormulaCode.all (FormulaCode.imp (centerCode (n+1) n) c),
      fun s => by
        simp only [List.foldr_cons,h,BoundedFormula.code_all]
        simp [step,quantify,peek]⟩

theorem output_complete {n : ℕ} (φ : Form n) :
    ∃ (p : Program) (c : ℕ), output p = (n,φ.code,c) := by
  obtain ⟨p,c,h⟩ := compile φ
  exact ⟨p,c,by rw [output,h]; rfl⟩

end Translate


end VCSimpler.FO.TriangleGraph.EffectiveTests
