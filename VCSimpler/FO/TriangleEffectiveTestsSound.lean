module

public import VCSimpler.FO.TriangleEffectiveTestsProgram

/-! # Correctness of the translation stack -/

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
variable {n : ℕ}

/-- On center assignments the two formulas agree, even before T2 is imposed. -/
def Good (a : Entry) : Prop :=
  ∃ φ : Form a.1, ∃ ψ : GraphValidity.Form a.1, φ.code = a.2.1 ∧ ψ.code = a.2.2 ∧
    ∀ (V : Type) (G : SimpleGraph V) (x : Fin a.1 → {v // Owner G v}),
      letI := model G
      letI := T2.decode Auxiliary.lang G
      ψ.Realize default (Subtype.val ∘ x) ↔ φ.Realize default x

theorem good_zero (n : ℕ) : Good (zero n) :=
  ⟨⊥,⊥,BoundedFormula.code_bot,BoundedFormula.code_bot,fun _ _ _ => Iff.rfl⟩

theorem good_leaf (o : Op) : Good (leaf o) := by
  rcases o with ⟨t,n,r,x⟩
  unfold leaf
  dsimp only
  split
  · rename_i h
    let i : Fin n := ⟨_,h.2.1⟩
    let j : Fin n := ⟨_,h.2.2⟩
    refine ⟨.equal (Auxiliary.EffectiveDiagram.slot i) (Auxiliary.EffectiveDiagram.slot j),
      _,by rw [BoundedFormula.code_def]; rfl,GraphValidity.code_equal i j,?_⟩
    exact fun _ _ v => Subtype.val_injective.eq_iff
  split
  · rename_i h
    obtain ⟨k,R,rfl⟩ := mem_symbols.mp (show r ∈ symbols from h.2.1)
    obtain ⟨len,hx⟩ := mem_tuples.mp h.2.2
    change x.length = k at len
    let f : Fin x.length → Fin n := fun i => ⟨x.get i,hx _ (List.get_mem _ i)⟩
    let a := f ∘ Fin.cast len.symm
    have e : List.ofFn (Fin.val ∘ a) = x :=
      (List.ofFn_congr len x.get).symm.trans (List.ofFn_get x)
    rw [← e]
    obtain ⟨ψ,c,hψ⟩ := codes_literal R true a
    exact ⟨_,ψ,code_rel R a,c,fun V G v => hψ V G (Subtype.val ∘ v)⟩
  exact good_zero _

theorem good_combine {a b : Entry} (ha : Good a) (hb : Good b) :
    Good (combine a b) := by
  rcases a with ⟨m,c,d⟩
  rcases b with ⟨n,e,f⟩
  by_cases h : m = n
  · subst n
    simp only [combine, ite_true]
    obtain ⟨φ,ψ,hφ,hψ,r⟩ := ha
    obtain ⟨χ,θ,hχ,hθ,s⟩ := hb
    refine ⟨φ.imp χ,ψ.imp θ,?_,?_,fun V G x => imp_congr (r V G x) (s V G x)⟩
    · rw [BoundedFormula.code_imp,hφ,hχ]
    · rw [BoundedFormula.code_imp,hψ,hθ]
  · simpa only [combine, h, ite_false] using good_zero 0

theorem good_quantify (n : ℕ) {a : Entry} (ha : Good a) : Good (quantify n a) := by
  rcases a with ⟨m,c,d⟩
  by_cases h : m = n+1
  · subst m
    simp only [quantify, ite_true]
    obtain ⟨φ,ψ,hφ,hψ,r⟩ := ha
    obtain ⟨θ,t,k⟩ := codes_center (Fin.last n)
    refine ⟨φ.all,(θ.imp ψ).all,by rw [BoundedFormula.code_all,hφ],
      by rw [BoundedFormula.code_all,BoundedFormula.code_imp,t,hψ]; rfl,?_⟩
    intro V G x
    let := model G
    let := T2.decode Auxiliary.lang G
    rw [BoundedFormula.realize_all,BoundedFormula.realize_all]
    simp only [BoundedFormula.realize_imp,k,Fin.snoc_last]
    have he (y : {v // Owner G v}) := r V G (Fin.snoc x y)
    simp only [Fin.comp_snoc] at he
    exact ⟨fun h y => (he y).mp (h y.val y.property),
      fun h y hy => (he ⟨y,hy⟩).mpr (h ⟨y,hy⟩)⟩
  · simpa only [quantify, h, ite_false] using good_zero 0

private theorem stack (p : Program) : ∀ a ∈ p.foldr step [], Good a := by
  induction p with
  | nil => simp
  | cons o p ih =>
    rw [List.foldr_cons]
    generalize p.foldr step [] = s at *
    have hd (l : List Entry) (h : ∀ a ∈ l, Good a) : Good (peek l) := by
      cases l with
      | nil => exact good_zero 0
      | cons a l => exact h a (by simp)
    have tl : ∀ a ∈ s.tail, Good a := fun a h => ih a (List.mem_of_mem_tail h)
    unfold step
    split
    · exact List.forall_mem_cons.mpr ⟨good_combine (hd _ ih) (hd _ tl),
        fun a h => tl a (List.mem_of_mem_tail h)⟩
    split
    · exact List.forall_mem_cons.mpr ⟨good_quantify _ (hd _ ih),tl⟩
    exact List.forall_mem_cons.mpr ⟨good_leaf _,ih⟩

theorem output_sound (p : Program) : Good (output p) := by
  have h := stack p
  unfold output
  cases he : p.foldr step [] with
  | nil => exact good_zero 0
  | cons a l => exact h a (by simp [he])

end Translate


end VCSimpler.FO.TriangleGraph.EffectiveTests
