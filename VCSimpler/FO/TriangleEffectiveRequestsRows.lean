module

public import VCSimpler.FO.TriangleEffectiveTestsAllow
public import VCSimpler.FO.TriangleEffectiveTestsExclusive
public import VCSimpler.FO.TriangleScheme

/-! # Coding finite rows in the T3 extension scheme -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveRequests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open EffectiveTests
open GraphValidity (edgeCode equalCode prim_edge prim_equal)
open Auxiliary.EffectiveAge (conjCode primrec_conjCode closeCode primrec_closeCode)
open FormulaCode (primrec₂_inf primrec₂_imp primrec_not)
open Primrec (const fst snd nat_add)

variable {n m : ℕ} {α : Type} [Primcodable α]

/-- The first n slots are the old tips. Each mask selects a subset of their indices. -/
def row {n : ℕ} (r : ℕ) : Set (Fin n) := {i | r.testBit i = true}

theorem row_surjective (A : Set (Fin n)) : ∃ r, row r = A := by
  classical
  refine ⟨∑ i ∈ A.toFinset.image Fin.val, 2 ^ i, ?_⟩
  ext i
  simp only [row, Set.mem_ofPred_eq, Nat.testBit_sum_two_pow, decide_eq_true_eq,
    Finset.mem_image, Set.mem_toFinset, Fin.val_inj]
  simp

def flag (m : ℕ) (b : Bool) := bif b then FormulaCode.top m else FormulaCode.bot m

theorem prim_flag : Primrec₂ flag :=
  Primrec.to₂ (Primrec.cond snd (FormulaCode.primrec_top.comp fst)
    (FormulaCode.primrec_bot.comp fst))

theorem codes_flag (m : ℕ) (b : Bool) :
    Codes m (flag m b) (fun _ _ _ => b = true) := by
  cases b
  · exact (bot m).congr fun _ _ _ => by simp
  · exact (top m).congr fun _ _ _ => by simp

def anyCode (m n : ℕ) (f : ℕ → ℕ) :=
  FormulaCode.not (conjCode m n fun j => FormulaCode.not (f j))

theorem prim_any {m n : α → ℕ} {f : α → ℕ → ℕ}
    (hm : Primrec m) (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => anyCode (m a) (n a) (f a) :=
  primrec_not.comp (primrec_conjCode hm hn (primrec_not.comp₂ hf))

theorem codes_any (f : ℕ → ℕ) (R : Fin n → Sem m) (h : ∀ i : Fin n, Codes m (f i) (R i)) :
    Codes m (anyCode m n f) (fun V G v => ∃ i, R i V G v) :=
  (codes_conj _ (fun i => fun V G v => ¬ R i V G v) (fun i => (h i).not)).not.congr
    fun _ _ _ => by simp

def listedCode (m n x : ℕ) := anyCode m n fun j => equalCode m j x

def rowCode (m n r x : ℕ) := anyCode m n fun j =>
  FormulaCode.inf (flag m (r.testBit j)) (equalCode m j x)

theorem prim_listed {m n x : α → ℕ} (hm : Primrec m) (hn : Primrec n) (hx : Primrec x) :
    Primrec fun a => listedCode (m a) (n a) (x a) :=
  prim_any hm hn (prim_equal (hm.comp fst) snd (hx.comp fst)).to₂

theorem prim_row {m n r x : α → ℕ} (hm : Primrec m) (hn : Primrec n)
    (hr : Primrec r) (hx : Primrec x) :
    Primrec fun a => rowCode (m a) (n a) (r a) (x a) :=
  prim_any hm hn (primrec₂_inf.comp
    (prim_flag.comp (hm.comp fst) (Primrec.nat_testBit.comp (hr.comp fst) snd))
    (prim_equal (hm.comp fst) snd (hx.comp fst))).to₂

theorem codes_listed (d : Fin n → Fin m) (hd : ∀ i, (d i).val = i.val) (x : Fin m) :
    Codes m (listedCode m n x) (fun _ _ v => v x ∈ Set.range (v ∘ d)) := by
  refine codes_any _ (fun i : Fin n => fun _ _ v => v (d i) = v x) ?_
  intro i
  exact hd i ▸ equal (d i) x

/-- A selected tip is recognized at every occurrence of the same vertex. -/
theorem codes_row (d : Fin n → Fin m) (hd : ∀ i, (d i).val = i.val) (r : ℕ) (x : Fin m) :
    Codes m (rowCode m n r x) (fun _ _ v => v x ∈ (v ∘ d) '' row r) := by
  refine codes_any _ (fun i : Fin n => fun _ _ v => i ∈ row r ∧ v (d i) = v x) ?_
  intro i
  have e := equal (d i) x
  rw [hd] at e
  exact (codes_flag m (r.testBit i)).inf e


end VCSimpler.FO.TriangleGraph.EffectiveRequests
