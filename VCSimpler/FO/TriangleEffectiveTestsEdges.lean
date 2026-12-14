module

public import VCSimpler.FO.TriangleEffectiveTestsSyntax

/-! # The finite graph conditions for triangle tests -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open TrianglePattern
open GraphValidity (edgeCode equalCode prim_edge prim_equal)
open FormulaCode (primrec₂_inf primrec₂_sup primrec_not)
open Primrec (const nat_add nat_lt)

variable {α : Type} [Primcodable α] {n : ℕ}

def triCode (n o a b : ℕ) :=
  FormulaCode.inf (edgeCode n o a) (FormulaCode.inf (edgeCode n o b) (edgeCode n a b))

theorem prim_tri {n o a b : α → ℕ} (hn : Primrec n) (ho : Primrec o)
    (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => triCode (n x) (o x) (a x) (b x) :=
  primrec₂_inf.comp (prim_edge hn ho ha)
    (primrec₂_inf.comp (prim_edge hn ho hb) (prim_edge hn ha hb))

theorem codes_tri (o a b : Fin n) :
    Codes n (triCode n o a b) (fun _ G v => Tri G (v o) (v a) (v b)) :=
  (adj o a).inf ((adj o b).inf (adj a b))

def ownerCode (n o a b c d : ℕ) :=
  FormulaCode.inf (triCode n o a b) (FormulaCode.inf (triCode n o c d)
    (FormulaCode.inf (FormulaCode.not (equalCode n c a)) (FormulaCode.not (equalCode n c b))))

theorem prim_owner {n o a b c d : α → ℕ} (hn : Primrec n) (ho : Primrec o)
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec fun x => ownerCode (n x) (o x) (a x) (b x) (c x) (d x) :=
  primrec₂_inf.comp (prim_tri hn ho ha hb) (primrec₂_inf.comp (prim_tri hn ho hc hd)
    (primrec₂_inf.comp (primrec_not.comp (prim_equal hn hc ha))
      (primrec_not.comp (prim_equal hn hc hb))))

theorem codes_owner (o a b c d : Fin n) :
    Codes n (ownerCode n o a b c d) (fun _ G v =>
      Tri G (v o) (v a) (v b) ∧ Tri G (v o) (v c) (v d) ∧ v c ≠ v a ∧ v c ≠ v b) :=
  (codes_tri o a b).inf ((codes_tri o c d).inf ((equal c a).not.inf (equal c b).not))

theorem prim_single {k i j : α → ℕ} (hk : Primrec k) (hi : Primrec i) (hj : Primrec j) :
    PrimrecPred fun a => TrianglePattern.Adj (k a) (i a) (j a) := by
  have tail {i j : α → ℕ} (hi : Primrec i) (hj : Primrec j) :
      PrimrecPred fun a => Pendant (k a) (i a) (j a) :=
    ((Primrec.eq.comp hi (const 0)).and (Primrec.eq.comp (nat_add.comp hj (const 3)) hk)).or
      (((Primrec.eq.comp hi (const 1)).and (Primrec.eq.comp (nat_add.comp hj (const 2)) hk)).or
        ((Primrec.eq.comp (nat_add.comp hi (const 2)) hk).and
          (Primrec.eq.comp (nat_add.comp hj (const 1)) hk)))
  have cycle : PrimrecPred fun a => Along (k a) (i a) (j a) :=
    (Primrec.eq.comp (nat_add.comp hi (const 1)) hj).or
      ((Primrec.eq.comp (nat_add.comp hj (const 1)) hi).or
        (((Primrec.eq.comp hi (const 0)).and (Primrec.eq.comp (nat_add.comp hj (const 4)) hk)).or
          ((Primrec.eq.comp hj (const 0)).and (Primrec.eq.comp (nat_add.comp hi (const 4)) hk))))
  exact ((nat_lt.comp (nat_add.comp hi (const 3)) hk).and
    ((nat_lt.comp (nat_add.comp hj (const 3)) hk).and cycle)).or
      ((tail hi hj).or (tail hj hi))

/-- Four cross-adjacency codes in row order. This works for general formulas
as well as atoms, so the same operation checks a proposed T3 row. -/
def linksCode (s : Bool) (a b c d : ℕ) : ℕ :=
  let one (p q r t : ℕ) := FormulaCode.inf p (FormulaCode.inf (FormulaCode.not q)
    (FormulaCode.inf (FormulaCode.not r) (FormulaCode.not t)))
  let two (p q r t : ℕ) := FormulaCode.inf p (FormulaCode.inf q
    (FormulaCode.inf (FormulaCode.not r) (FormulaCode.not t)))
  bif s then FormulaCode.sup (one a b c d) (FormulaCode.sup (one b a c d)
    (FormulaCode.sup (one c d a b) (one d c a b)))
  else FormulaCode.sup (two a d b c) (two b c a d)

theorem prim_links {s : α → Bool} {a b c d : α → ℕ} (hs : Primrec s)
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec fun x => linksCode (s x) (a x) (b x) (c x) (d x) := by
  have one {p q r t : α → ℕ} (hp : Primrec p) (hq : Primrec q) (hr : Primrec r)
      (ht : Primrec t) := primrec₂_inf.comp hp (primrec₂_inf.comp (primrec_not.comp hq)
        (primrec₂_inf.comp (primrec_not.comp hr) (primrec_not.comp ht)))
  have two {p q r t : α → ℕ} (hp : Primrec p) (hq : Primrec q) (hr : Primrec r)
      (ht : Primrec t) := primrec₂_inf.comp hp (primrec₂_inf.comp hq
        (primrec₂_inf.comp (primrec_not.comp hr) (primrec_not.comp ht)))
  exact Primrec.cond hs (primrec₂_sup.comp (one ha hb hc hd) (primrec₂_sup.comp
    (one hb ha hc hd) (primrec₂_sup.comp (one hc hd ha hb) (one hd hc ha hb))))
    (primrec₂_sup.comp (two ha hd hb hc) (two hb hc ha hd))

theorem codes_links {a b c d : ℕ} {A B : ∀ V : Type, SimpleGraph V → (Fin n → V) → Set V}
    {x y : Fin n} (s : Prop) [Decidable s]
    (ha : Codes n a (fun V G v => v x ∈ A V G v))
    (hb : Codes n b (fun V G v => v y ∈ A V G v))
    (hc : Codes n c (fun V G v => v x ∈ B V G v))
    (hd : Codes n d (fun V G v => v y ∈ B V G v)) :
    Codes n (linksCode (decide s) a b c d)
      (fun V G v => Links s (A V G v) (B V G v) (v x) (v y)) := by
  by_cases h : s
  · simp only [linksCode, h, decide_true, Bool.cond_true, Links, ite_true]
    exact (ha.inf (hb.not.inf (hc.not.inf hd.not))).sup
      ((hb.inf (ha.not.inf (hc.not.inf hd.not))).sup
        ((hc.inf (hd.not.inf (ha.not.inf hb.not))).sup (hd.inf (hc.not.inf (ha.not.inf hb.not)))))
  · simp only [linksCode, h, decide_false, Bool.cond_false, Links, ite_false]
    exact (ha.inf (hd.inf (hb.not.inf hc.not))).sup (hb.inf (hc.inf (ha.not.inf hd.not)))

end VCSimpler.FO.TriangleGraph.EffectiveTests
