module

public import VCSimpler.FO.TriangleValiditySyntax
public import TauCeti.Computability.Primrec.Bitwise

/-! # Effective finite conjunctions and existential closure in the graph language

Work directly with the bound slots of a sentence. The two atomic codes use
Mathlib's list encoding, with the adjacency symbol numbered zero. Every
construction is uniform in the number of slots, including zero.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveAge

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph

abbrev Form (n : ℕ) := lang.BoundedFormula Empty n

variable {n m : ℕ} {α : Type} [Primcodable α]

def same (i j : Fin n) : Form n := .equal (GraphValidity.var i) (GraphValidity.var j)

/-- Conjoin the entries in increasing order, starting with truth. -/
def conj : {m : ℕ} → (Fin m → Form n) → Form n
  | 0, _ => ⊤
  | m+1, f => conj (fun i : Fin m => f i.castSucc) ⊓ f (Fin.last m)

def conjCode (n m : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (FormulaCode.top n) (fun i r => FormulaCode.inf r (f i)) m

theorem code_conj (f : Fin m → Form n) (g : ℕ → ℕ) (h : ∀ i, (f i).code = g i) :
    (conj f).code = conjCode n m g := by
  induction m with
  | zero => exact BoundedFormula.code_top
  | succ m ih =>
    rw [conj, BoundedFormula.code_inf, ih _ (fun i => h i.castSucc), h]
    rfl

theorem realize_conj {M : Type} [lang.Structure M] (f : Fin m → Form n) (v : Fin n → M) :
    (conj f).Realize default v ↔ ∀ i, (f i).Realize default v := by
  induction m with
  | zero => simp [conj]
  | succ m ih => rw [conj, BoundedFormula.realize_inf, ih, Fin.forall_fin_succ']

theorem primrec_conjCode {n m : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Primrec n) (hm : Primrec m) (hf : Primrec₂ f) :
    Primrec fun a => conjCode (n a) (m a) (f a) :=
  Primrec.nat_rec' (h := fun a p => FormulaCode.inf p.2 (f a p.1)) hm
    (FormulaCode.primrec_top.comp hn)
    (FormulaCode.primrec₂_inf.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂

/-- Existentially bind all the slots of a formula code. -/
def closeCode (n c : ℕ) : ℕ := FormulaCode.ex^[n] c

theorem code_exs (φ : Form n) : φ.exs.code = closeCode n φ.code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BoundedFormula.exs, ih, BoundedFormula.code_ex]
    rfl

theorem primrec_closeCode : Primrec₂ closeCode :=
  (Primrec.nat_iterate (h := fun _ => FormulaCode.ex) Primrec.fst Primrec.snd
    (FormulaCode.primrec_ex.comp Primrec.snd).to₂).to₂

end VCSimpler.FO.Auxiliary.EffectiveAge
