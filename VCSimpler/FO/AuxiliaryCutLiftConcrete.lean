module

public import VCSimpler.FO.AuxiliaryCutLift
public import VCSimpler.FO.AuxiliaryExceptionIso
public import VCSimpler.FO.AuxiliaryStableMatchTail

/-! # Concrete matched cuts along cofinal marked paths -/

@[expose] public section

namespace VCSimpler.FO

namespace Auxiliary.CutLift.Concrete

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival Survival.StableMatch Restriction Unsigned.System

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ThresholdIso A.order B.order}

/-- A matched cut with a fixed enumeration of the survivors on the last level.
Those same runs realize the matched table at every subsequent level. -/
structure Core (A : Laws M) (B : Laws N) (c : A.order.Cofinal) (d : B.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    (hp : MarkedPath p) (hq : MarkedPath q)
    (R : ℕ → (P : Set M) → (P → N) → Prop) where
  block : BlockMatch (system (l := A) c hp) (system (l := B) d hq)
  r : Fin block.size → Run p
  t : Fin block.size → Run q
  hr : ∀ x, point A (r x) = block.left x
  ht : ∀ x, point B (t x) = block.right x
  height : ℕ
  dom : Set M
  map : dom → N
  left : FullCut p (univ.image r) height dom
  right : FullCut q (univ.image t) height (Set.range map)
  matched : R height dom map
  stable : ∀ i ≥ height, ∃ P : UnsignedCode.Data (Fin block.size),
    Realized A (i+1) P (edges r i) (places r i) ∧
    Realized B (i+1) P (edges t i) (places t i)
  leftStep : ∀ i ≥ height, Step (i+1) (p (i+1)) (supportAt (univ.image r) i)
    (supportAt (univ.image r) (i+1))
  rightStep : ∀ i ≥ height, Step (i+1) (q (i+1)) (supportAt (univ.image t) i)
    (supportAt (univ.image t) (i+1))
  top : ↥(places r height) ≃ ↥(places t height)
  carries : Carries (edges r height) (edges t height) top
  agrees : ∀ x : dom, ∀ hx : x.val ∈ places r height, map x = (top ⟨x.val,hx⟩).val

/-- Specialize to a single isomorphism of the threshold orders. -/
abbrev Cut (A : Laws M) (B : Laws N) (c : A.order.Cofinal) (d : B.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    (hp : MarkedPath p) (hq : MarkedPath q) (e : ThresholdIso A.order B.order) :=
  Core A B c d hp hq (Exceptional.Match A B e)

/-- The only diagram to match before filling the rest of the request by S5. -/
structure Advanced (C : Cut A B c d hp hq e) {k : ℕ} (r : Fin k → Run p) (t : Fin k → Run q)
    (i : ℕ) where
  f : continuation C.dom p (univ.image r) i → N
  matched : (diagram (i+1) (Subtype.val : continuation C.dom p (univ.image r) i → M)).Matches f
  orders : ∀ x, ∀ hx : InOrder x.val, f x = (e.toEquiv ⟨x.val,hx⟩).val
  path : ∀ x, x.val = p i → f x = q i
  old : ∀ x, ∀ hx : x.val ∈ C.dom, f x = C.map ⟨x.val,hx⟩
  top : ↥(places r i) ≃ ↥(places t i)
  carries : Carries (edges r i) (edges t i) top
  agrees : ∀ x, ∀ hx : x.val ∈ places r i, f x = (top ⟨x.val,hx⟩).val

def Advance (A : Laws M) (B : Laws N) (c : A.order.Cofinal) (d : B.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    (hp : MarkedPath p) (hq : MarkedPath q) (e : ThresholdIso A.order B.order) : Prop :=
  ∀ (C : Cut A B c d hp hq e) (m : BlockMatch (system (l := A) c hp) (system (l := B) d hq)),
    C.block ≤ m → ∀ (r : Fin m.size → Run p) (t : Fin m.size → Run q),
    (∀ x, point A (r x) = m.left x) → (∀ x, point B (t x) = m.right x) →
    ∀ k, ∃ i ≥ k, Nonempty (Advanced C r t i)

end Auxiliary.CutLift.Concrete

end VCSimpler.FO
