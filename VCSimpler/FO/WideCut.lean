module

public import VCSimpler.FO.AuxiliaryCutLiftConcrete
public import VCSimpler.FO.WideOrderCut

/-! # Stable cuts over a finite order correspondence -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideOrder

open FirstOrder Survival

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]

/-- A move can extend the order correspondence as well as the matched diagrams. -/
abbrev Cut (A : Laws M) (B : Laws N) (c : A.order.Cofinal) (d : B.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    (hp : MarkedPath p) (hq : MarkedPath q) (e : WideOrder A.order B.order) :=
  CutLift.Concrete.Core A B c d hp hq (Match A B e)

end VCSimpler.FO.Auxiliary.WideOrder
