module

public import VCSimpler.FO.TriangleEffectiveTestsExclusive

/-! # Primitive recursive simultaneous enumeration of auxiliary and translated formulas -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open scoped Auxiliary.EffectiveDiagram
open Auxiliary.EffectiveDiagram (Symbol symbolCode Form tuples mem_tuples primrec_tuples
  relCode primrec_relCode)
open Primrec (fst snd const)
namespace Translate

/-- Each stack entry has the arity and the two syntax codes. -/
abbrev Entry := ℕ × ℕ × ℕ
abbrev Op := ℕ × ℕ × Symbol × List ℕ
abbrev Program := List Op

def zero (n : ℕ) : Entry := (n, FormulaCode.bot n, FormulaCode.bot n)
def peek (s : List Entry) := s.head?.getD (zero 0)

def leaf (o : Op) : Entry :=
  let (t,n,r,x) := o
  if t = 1 ∧ r.1 < n ∧ r.2 < n then
    (n,GraphValidity.equalCode n r.1 r.2,GraphValidity.equalCode n r.1 r.2)
  else if t = 2 ∧ Auxiliary.EffectiveTests.symbolArity r.2.unpair = some r.1 ∧
      x ∈ tuples n r.1 then
    (n,relCode n (r,x),literal n true (r,x))
  else zero n

def combine (a b : Entry) : Entry :=
  if a.1 = b.1 then
    (a.1,FormulaCode.imp a.2.1 b.2.1,FormulaCode.imp a.2.2 b.2.2)
  else zero 0

def quantify (n : ℕ) (a : Entry) : Entry :=
  if a.1 = n+1 then
    (n,FormulaCode.all a.2.1,FormulaCode.all (FormulaCode.imp (centerCode (n+1) n) a.2.2))
  else zero 0

def step (o : Op) (s : List Entry) :=
  if o.1 = 3 then combine (peek s) (peek s.tail) :: s.tail.tail
  else if o.1 = 4 then quantify o.2.1 (peek s) :: s.tail
  else leaf o :: s

def output (p : Program) := peek (p.foldr step [])

theorem prim_zero : Primrec zero :=
  Primrec.id.pair (FormulaCode.primrec_bot.pair FormulaCode.primrec_bot)

theorem prim_peek : Primrec peek :=
  Primrec.option_getD.comp Primrec.list_head? (const _)

theorem prim_leaf : Primrec leaf := by
  have n : Primrec fun o : Op => o.2.1 := fst.comp snd
  have r : Primrec fun o : Op => o.2.2.1 := fst.comp (snd.comp snd)
  have x : Primrec fun o : Op => o.2.2.2 := snd.comp (snd.comp snd)
  have eq := GraphValidity.prim_equal n (fst.comp r) (snd.comp r)
  have mem : PrimrecPred fun o : Op => o.2.2.2 ∈ tuples o.2.1 o.2.2.1.1 :=
    ((show PrimrecRel (@Eq (List ℕ)) from Primrec.eq).exists_mem_list.comp
      (primrec_tuples.comp n (fst.comp r)) x).of_eq fun o => by simp
  exact Primrec.ite ((Primrec.eq.comp fst (const 1)).and
    ((Primrec.nat_lt.comp (fst.comp r) n).and (Primrec.nat_lt.comp (snd.comp r) n)))
    (n.pair (eq.pair eq))
    (Primrec.ite ((Primrec.eq.comp fst (const 2)).and ((primrec_symbols.comp r).and mem))
      (n.pair ((primrec_relCode.comp n (r.pair x)).pair (prim_literal n (const true) (r.pair x))))
      (prim_zero.comp n))

theorem prim_combine : Primrec₂ combine :=
  Primrec.ite (Primrec.eq.comp (fst.comp fst) (fst.comp snd))
    ((fst.comp fst).pair ((FormulaCode.primrec₂_imp.comp
      (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))).pair
      (FormulaCode.primrec₂_imp.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd)))))
    (const _)

theorem prim_quantify : Primrec₂ quantify :=
  Primrec.ite (Primrec.eq.comp (fst.comp snd) (Primrec.succ.comp fst))
    (fst.pair ((FormulaCode.primrec_all.comp (fst.comp (snd.comp snd))).pair
      (FormulaCode.primrec_all.comp (FormulaCode.primrec₂_imp.comp
        (primrec_centerCode.comp (Primrec.succ.comp fst) fst) (snd.comp (snd.comp snd))))))
    (const _)

theorem prim_step : Primrec₂ step :=
  Primrec.ite (Primrec.eq.comp (fst.comp fst) (const 3))
    (Primrec.list_cons.comp (prim_combine.comp (prim_peek.comp snd)
      (prim_peek.comp (Primrec.list_tail.comp snd)))
      (Primrec.list_tail.comp (Primrec.list_tail.comp snd)))
    (Primrec.ite (Primrec.eq.comp (fst.comp fst) (const 4))
      (Primrec.list_cons.comp (prim_quantify.comp (fst.comp (snd.comp fst)) (prim_peek.comp snd))
        (Primrec.list_tail.comp snd))
      (Primrec.list_cons.comp (prim_leaf.comp fst) snd))

theorem prim_output : Primrec output :=
  prim_peek.comp (Primrec.list_foldr (h := fun _ p => step p.1 p.2) Primrec.id (const [])
    (prim_step.comp (fst.comp snd) (snd.comp snd)).to₂)

end Translate


end VCSimpler.FO.TriangleGraph.EffectiveTests
