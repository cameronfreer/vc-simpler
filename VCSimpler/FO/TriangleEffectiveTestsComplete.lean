module

public import VCSimpler.FO.TriangleEffectiveTestsProgram

/-! # Coverage of the simultaneous syntax enumeration -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti Encodable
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

/-- Count letters, variable slots and symbol indices. This bound only
certifies decidability of parsing, and need not be used for execution. -/
def cost {n : ℕ} (φ : Form n) : ℕ :=
  n + φ.listEncode.length + (φ.listEncode.map encode).sum

def Within (b : ℕ) (o : Op) : Prop :=
  o.1 ≤ 4 ∧ o.2.1 ≤ b ∧ o.2.2.1.1 ≤ b ∧ o.2.2.1.2 ≤ b ∧
  o.2.2.2.length ≤ b ∧ ∀ i ∈ o.2.2.2, i ≤ b

theorem compile_bounded {n : ℕ} (φ : Form n) (b : ℕ) (hb : cost φ ≤ b) :
    ∃ (p : Program) (c : ℕ), (∀ s, p.foldr step s = (n,φ.code,c) :: s) ∧
      p.length ≤ φ.listEncode.length ∧ ∀ o ∈ p, Within b o := by
  induction φ with
  | @falsum n =>
    refine ⟨[(0,n,(0,0),[])],FormulaCode.bot n, ?_, ?_⟩
    · intro s
      change _ = (n,(⊥ : Form n).code,_) :: s
      simp [step,leaf,zero,BoundedFormula.code_bot]
    · simp [Within,BoundedFormula.listEncode]
      unfold cost at hb
      omega
  | @equal n a t =>
    obtain ⟨i,rfl⟩ := term a
    obtain ⟨j,rfl⟩ := term t
    have eq : (BoundedFormula.equal (Auxiliary.EffectiveDiagram.slot i)
        (Auxiliary.EffectiveDiagram.slot j) : Form n).code = GraphValidity.equalCode n i j := by
      rw [BoundedFormula.code_def]
      rfl
    refine ⟨[(1,n,(i,j),[])],GraphValidity.equalCode n i j,fun s => by simp [step,leaf,eq], ?_⟩
    simp [Within,BoundedFormula.listEncode]
    unfold cost at hb
    omega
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
    refine ⟨[(2,n,r,x)],literal n true (r,x),?_, ?_, ?_⟩
    · intro s
      rw [code_rel]
      simp [step,leaf,hr,hx]
      rfl
    · simp [BoundedFormula.listEncode]
    · have hn : n ≤ b := by unfold cost at hb; omega
      have hc : Nat.pair r.1 r.2 ≤ b := by
        simp only [cost,BoundedFormula.listEncode,List.map_append,List.sum_append,
          List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
          encode_inr,encode_inl] at hb
        change encode (⟨k,R⟩ : Auxiliary.EffectiveDiagram.Relation) ≤ b
        omega
      have ht := (Nat.left_le_pair ..).trans hc
      refine List.forall_mem_cons.mpr ⟨⟨show 2 ≤ 4 by decide,hn,ht,(Nat.right_le_pair ..).trans hc,
        ?_,fun i hi => le_trans ((mem_tuples.mp hx).2 i hi).le hn⟩,by simp⟩
      exact ((mem_tuples.mp hx).1.le.trans ht)
  | @imp n φ ψ ih ik =>
    simp only [cost,BoundedFormula.listEncode,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,List.length_append,List.length_cons] at hb
    obtain ⟨p,c,h,l,f⟩ := ih (by unfold cost; omega)
    obtain ⟨q,d,k,m,g⟩ := ik (by unfold cost; omega)
    refine ⟨(3,n,(0,0),[]) :: (p ++ q),FormulaCode.imp c d,?_, ?_, ?_⟩
    · intro s
      simp only [List.foldr_cons,List.foldr_append,h,k,BoundedFormula.code_imp]
      simp [step,combine,peek]
    · simp only [List.length_cons,List.length_append,BoundedFormula.listEncode]
      omega
    · exact List.forall_mem_cons.mpr ⟨by simp [Within]; omega,
        fun i hi => (List.mem_append.mp hi).elim (f i) (g i)⟩
  | @all n φ ih =>
    simp only [cost,BoundedFormula.listEncode,List.map_cons,List.sum_cons,
      List.length_cons] at hb
    obtain ⟨p,c,h,l,f⟩ := ih (by unfold cost; omega)
    refine ⟨(4,n,(0,0),[]) :: p,FormulaCode.all (FormulaCode.imp (centerCode (n+1) n) c),
      ?_, ?_, List.forall_mem_cons.mpr ⟨by simp [Within]; omega,f⟩⟩
    · intro s
      simp only [List.foldr_cons,h,BoundedFormula.code_all]
      simp [step,quantify,peek]
    · exact Nat.succ_le_succ l

theorem compile {n : ℕ} (φ : Form n) :
    ∃ (p : Program) (c : ℕ), ∀ s, p.foldr step s = (n,φ.code,c) :: s := by
  obtain ⟨p,c,h,_⟩ := compile_bounded φ _ le_rfl
  exact ⟨p,c,h⟩

theorem output_complete {n : ℕ} (φ : Form n) :
    ∃ (p : Program) (c : ℕ), output p = (n,φ.code,c) := by
  obtain ⟨p,c,h⟩ := compile φ
  exact ⟨p,c,by rw [output,h]; rfl⟩

end Translate


end VCSimpler.FO.TriangleGraph.EffectiveTests
