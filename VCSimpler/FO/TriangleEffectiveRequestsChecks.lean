module

public import VCSimpler.FO.TriangleEffectiveRequestsNewTest

/-! # The finite condition on all tests completed by one new triangle -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveRequests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open EffectiveTests
open GraphValidity (edgeCode equalCode prim_edge prim_equal)
open Auxiliary.EffectiveAge (conjCode primrec_conjCode closeCode primrec_closeCode)
open FormulaCode (primrec₂_inf primrec₂_imp primrec_not)
open Primrec (const fst snd nat_add)

variable {α : Type} [Primcodable α] {n k m : ℕ} {V : Type}

def atLength (p : Input) (k : ℕ) :=
  if 6 ≤ k then conjCode (p.1+1) k (checkAt p k) else FormulaCode.top (p.1+1)

/-- A tip list of length n supplies at most n old centers, even with repeats. -/
def checks (p : Input) := conjCode (p.1+1) (p.1+2) (atLength p)

theorem prim_atLength : Primrec₂ atLength := by
  have t : Primrec fun a : Input × ℕ => a.1.1 + 1 := Primrec.succ.comp (fst.comp fst)
  exact Primrec.ite (Primrec.nat_le.comp (const 6) snd)
    (primrec_conjCode t snd (prim_checkAt (fst.comp fst) (snd.comp fst) snd).to₂)
    (FormulaCode.primrec_top.comp t)

theorem prim_checks : Primrec checks :=
  primrec_conjCode (Primrec.succ.comp fst) (nat_add.comp fst (const 2)) prim_atLength

def Checked (G : SimpleGraph V) (d : Fin n → V) (o : V) (r s : ℕ) :=
  ∀ k : Fin (n+2), 6 ≤ k.val → ∀ i : Fin k.val, AtPosition G d o r s i

theorem codes_atLength (n r s k : ℕ) :
    Codes (n+1) (atLength (n,r,s) k) (fun _ G v => 6 ≤ k → ∀ i : Fin k,
      AtPosition G (v ∘ Fin.castSucc) (v (Fin.last n)) r s i) := by
  unfold atLength
  split
  · rename_i h
    exact (codes_conj _ (fun i : Fin k => fun _ G v =>
      AtPosition G (v ∘ Fin.castSucc) (v (Fin.last n)) r s i)
      (codes_checkAt n r s)).congr fun _ _ _ => (imp_iff_right h).symm
  · rename_i h
    exact (top _).congr fun _ _ _ => by simp [h]

theorem codes_checks (n r s : ℕ) :
    Codes (n+1) (checks (n,r,s))
      (fun _ G v => Checked G (v ∘ Fin.castSucc) (v (Fin.last n)) r s) :=
  codes_conj _ (fun k : Fin (n+2) => fun _ G v =>
    6 ≤ k.val → ∀ i : Fin k.val, AtPosition G (v ∘ Fin.castSucc) (v (Fin.last n)) r s i)
    (fun k => codes_atLength n r s k)

theorem checked_iff {G : SimpleGraph V} (law : Laws G) (d : Fin n → V) (o : V) (r s : ℕ) :
    Checked G d o r s ↔ ∀ k, 6 ≤ k → ∀ i c,
      NewTest G (Set.range d) (d '' row r) (d '' row s) o i c →
        Scheme.answers Auxiliary.lang G k c := by
  constructor
  · intro h k hk i c new
    exact h ⟨k,Nat.lt_succ_of_le (new.bound law d rfl)⟩ hk i c new
  · exact fun h k => h k


end VCSimpler.FO.TriangleGraph.EffectiveRequests
