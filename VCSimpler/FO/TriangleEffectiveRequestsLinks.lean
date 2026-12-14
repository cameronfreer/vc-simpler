module

public import VCSimpler.FO.TriangleEffectiveRequestsRows

/-! # The old triangles and the new cross edges of a completed test -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveRequests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open EffectiveTests
open GraphValidity (edgeCode equalCode prim_edge prim_equal)
open Auxiliary.EffectiveAge (conjCode primrec_conjCode closeCode primrec_closeCode)
open FormulaCode (primrec₂_inf primrec₂_imp primrec_not)
open Primrec (const fst snd nat_add)
open TrianglePattern

variable {n m k : ℕ} {α : Type} [Primcodable α] {V : Type}

def exceptAt (m i j c : ℕ) := if i = j then FormulaCode.top m else c

theorem prim_except {m i j c : α → ℕ} (hm : Primrec m) (hi : Primrec i)
    (hj : Primrec j) (hc : Primrec c) :
    Primrec fun a => exceptAt (m a) (i a) (j a) (c a) :=
  Primrec.ite (Primrec.eq.comp hi hj) (FormulaCode.primrec_top.comp hm) hc

theorem codes_except (i j : Fin k) {c : ℕ} {P : Sem m} (h : Codes m c P) :
    Codes m (exceptAt m i j c) (fun V G v => i ≠ j → P V G v) := by
  by_cases e : i = j
  · subst j
    rw [exceptAt,ite_eq_left rfl]
    exact (top _).congr fun _ _ _ => by simp
  rw [exceptAt,ite_eq_right (fun h => e (Fin.ext h))]
  exact h.congr fun _ _ _ => (imp_iff_right e).symm

/-- Read the cross edges to position i from the proposed rows. -/
def oldCode (m n r s k i j c x y : ℕ) :=
  exceptAt m j i (FormulaCode.inf (listedCode m n x)
    (FormulaCode.inf (listedCode m n y)
    (FormulaCode.inf (centerCode m c)
    (FormulaCode.inf (triCode m c x y)
      (linksCode (decide (TrianglePattern.Adj k i j))
        (rowCode m n r x) (rowCode m n r y) (rowCode m n s x) (rowCode m n s y))))))

theorem prim_old {m n r s k i j c x y : α → ℕ} (hm : Primrec m) (hn : Primrec n)
    (hr : Primrec r) (hs : Primrec s) (hk : Primrec k) (hi : Primrec i) (hj : Primrec j)
    (hc : Primrec c) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => oldCode (m a) (n a) (r a) (s a) (k a) (i a) (j a) (c a) (x a) (y a) :=
  prim_except hm hj hi (primrec₂_inf.comp (prim_listed hm hn hx)
    (primrec₂_inf.comp (prim_listed hm hn hy)
    (primrec₂_inf.comp (primrec_centerCode.comp hm hc)
    (primrec₂_inf.comp (prim_tri hm hc hx hy)
      (prim_links (prim_single hk hi hj).decide (prim_row hm hn hr hx)
        (prim_row hm hn hr hy) (prim_row hm hn hs hx) (prim_row hm hn hs hy))))))

def Old (G : SimpleGraph V) (d : Fin n → V) (r s : ℕ) (i j : Fin k) (c x y : V) :=
  j ≠ i → x ∈ Set.range d ∧ y ∈ Set.range d ∧ Owner G c ∧ Tri G c x y ∧
    Links (Single i j) (d '' row r) (d '' row s) x y

theorem codes_old (d : Fin n → Fin m) (hd : ∀ i, (d i).val = i.val)
    (r s : ℕ) (i j : Fin k) (c x y : Fin m) :
    Codes m (oldCode m n r s k i j c x y)
      (fun _ G v => Old G (v ∘ d) r s i j (v c) (v x) (v y)) := by
  have a := codes_links (x := x) (y := y)
    (A := fun _ _ v => (v ∘ d) '' row r) (B := fun _ _ v => (v ∘ d) '' row s)
    (TrianglePattern.Adj k i j) (codes_row d hd r x) (codes_row d hd r y)
      (codes_row d hd s x) (codes_row d hd s y)
  exact codes_except j i ((codes_listed d hd x).inf ((codes_listed d hd y).inf
    ((codes_center c).inf ((codes_tri c x y).inf a))))

/-- Edges between two old positions are evaluated in the graph. -/
def crossCode (m k i j l a b x y : ℕ) :=
  exceptAt m j i (exceptAt m l i (exceptAt m j l
    (linksCode (decide (TrianglePattern.Adj k j l))
      (edgeCode m a x) (edgeCode m a y) (edgeCode m b x) (edgeCode m b y))))

theorem prim_cross {m k i j l a b x y : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hi : Primrec i) (hj : Primrec j) (hl : Primrec l) (ha : Primrec a)
    (hb : Primrec b) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun z => crossCode (m z) (k z) (i z) (j z) (l z) (a z) (b z) (x z) (y z) :=
  prim_except hm hj hi (prim_except hm hl hi (prim_except hm hj hl
    (prim_links (prim_single hk hj hl).decide (prim_edge hm ha hx) (prim_edge hm ha hy)
      (prim_edge hm hb hx) (prim_edge hm hb hy))))

def Cross (G : SimpleGraph V) (i j l : Fin k) (a b x y : V) :=
  j ≠ i → l ≠ i → j ≠ l →
    Links (Single j l) {z | G.Adj a z} {z | G.Adj b z} x y

theorem codes_cross (i j l : Fin k) (a b x y : Fin m) :
    Codes m (crossCode m k i j l a b x y)
      (fun _ G v => Cross G i j l (v a) (v b) (v x) (v y)) :=
  codes_except j i (codes_except l i (codes_except j l (codes_links (x := x) (y := y)
    (A := fun _ G v => {z | G.Adj (v a) z}) (B := fun _ G v => {z | G.Adj (v b) z})
    (TrianglePattern.Adj k j l) (adj a x) (adj a y) (adj b x) (adj b y))))


end VCSimpler.FO.TriangleGraph.EffectiveRequests
