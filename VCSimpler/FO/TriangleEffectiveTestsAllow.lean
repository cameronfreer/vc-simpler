module

public import VCSimpler.FO.TriangleEffectiveTestsLiteral

/-! # Effective test conditions for T3 -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open Auxiliary.EffectiveTests (literalAt primrec_literalAt literalAt_iff)
open Auxiliary.EffectiveDiagram (signed primrec_signed symbolCode)
open Primrec (fst snd const)
open TestIndices (Atom)

variable {k n : ℕ}

theorem Codes.signed {c : ℕ} {P : Sem n} (h : Codes n c P) (b : Bool) :
    Codes n (signed b c) (fun V G v => P V G v ↔ b = true) := by
  cases b
  · exact h.not.congr fun _ _ _ => by simp
  · exact h.congr fun _ _ _ => by simp

/-- At an unused length there is no restriction. At a used length, read the
positive test at the prescribed arguments and compare with the required sign. -/
def allowCode (n : ℕ) (x : List ℕ) :=
  ((literalAt x.length).map fun d =>
    signed d.1 (literal n true (d.2.1,d.2.2.map fun i => x.getD i 0))).getD (FormulaCode.top n)

theorem primrec_allowCode : Primrec₂ allowCode :=
  Primrec.to₂ (Primrec.option_getD.comp
    (Primrec.option_map (primrec_literalAt.comp (Primrec.list_length.comp snd))
      (primrec_signed.comp (fst.comp snd) (prim_literal (fst.comp fst) (const true)
        ((fst.comp (snd.comp snd)).pair (Primrec.list_map (snd.comp (snd.comp snd))
          ((Primrec.list_getD 0).comp (snd.comp (fst.comp fst)) snd).to₂)))).to₂)
    (FormulaCode.primrec_top.comp fst))

private theorem select (a : Atom Auxiliary.lang) (x : Fin a.size → Fin n) :
    (List.ofFn (Fin.val ∘ a.slots)).map (fun i => (List.ofFn (Fin.val ∘ x)).getD i 0) =
      List.ofFn (Fin.val ∘ (x ∘ index a)) := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have lt : (a.slots i).val < (List.ofFn (Fin.val ∘ x)).length := by
    rw [List.length_ofFn]
    exact (a.slots i).isLt.trans_le a.arity_le_size
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ lt, List.getElem_ofFn]
  rfl

theorem codes_allow (x : Fin k → Fin n) :
    Codes n (allowCode n (List.ofFn (Fin.val ∘ x)))
      (fun _ G v => Scheme.answers Auxiliary.lang G k (v ∘ x)) := by
  rw [allowCode, List.length_ofFn]
  have read (V : Type) (G : SimpleGraph V) (v : Fin k → V) :
      let _ := model G
      let _ : Auxiliary.lang.Structure V :=
        { funMap := fun f => nomatch f
          RelMap := fun R y => (T2.literal R true).Realize y }
      Scheme.answers Auxiliary.lang G k v ↔ reports Auxiliary.lang V k v := by
    intro _ _
    exact Scheme.on_tuple (L := Auxiliary.lang) (G := G) (u := id) (fun _ _ => Iff.rfl) k v
  cases he : literalAt k with
  | none =>
    refine (top n).congr fun V G v => iff_of_true trivial ((read V G _).mpr ?_)
    intro a ha
    have e := literalAt_iff.mpr ⟨a,ha,rfl,rfl⟩
    rw [he] at e
    cases e
  | some d =>
    obtain ⟨b,d⟩ := d
    obtain ⟨a,rfl,rfl,rfl⟩ := literalAt_iff.mp he
    simp only [Option.map_some, Option.getD_some, select]
    refine ((codes_literal a.symbol true (x ∘ index a)).signed a.sign).congr ?_
    intro V G v
    let := model G
    let aux : Auxiliary.lang.Structure V :=
      { funMap := fun f => nomatch f
        RelMap := fun R y => (T2.literal R true).Realize y }
    exact ((read V G (v ∘ x)).trans (reports_at a (v ∘ x))).symm


end VCSimpler.FO.TriangleGraph.EffectiveTests
