module

public import VCSimpler.FO.TriangleEffectiveRequestsMatrix

/-! # Compiling the condition on a proposed new test -/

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

def distinctCode (t k : ℕ) := grid (t+k) k fun j l =>
  exceptAt (t+k) j l (FormulaCode.not (equalCode (t+k) (t+j) (t+l)))

theorem prim_distinct : Primrec₂ distinctCode := by
  have ht : Primrec (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.1.1) := fst.comp (fst.comp fst)
  have hm : Primrec (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.1.1 + a.1.1.2) :=
    Primrec.nat_add.comp (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst))
  change Primrec fun p : ℕ × ℕ => distinctCode p.1 p.2
  exact prim_grid (nat_add.comp fst snd) snd
    (prim_except hm (snd.comp fst) snd (primrec_not.comp
      (prim_equal hm (nat_add.comp ht (snd.comp fst)) (nat_add.comp ht snd))))

theorem codes_distinct (t k : ℕ) :
    Codes (t+k) (distinctCode t k) (fun _ _ v => Function.Injective (v ∘ Fin.natAdd t)) := by
  refine (codes_grid _ (fun j l : Fin k => fun _ _ v =>
    j ≠ l → v (j.natAdd t) ≠ v (l.natAdd t))
    (fun j l => codes_except j l (equal (j.natAdd t) (l.natAdd t)).not)).congr ?_
  exact fun _ _ _ => Function.injective_iff_pairwise_ne.symm

/-- The old tips and the proposed center are parameters. The last k slots hold
the ordered centers whose test could be completed by the new triangle. -/
def newTestCode (p : Input) (k i : ℕ) :=
  FormulaCode.inf (distinctCode (p.1+1) k)
    (FormulaCode.inf (equalCode (p.1+1+k) (p.1+1+i) p.1)
      (closeCode k (closeCode k (matrix p k i))))

theorem prim_newTest {p : α → Input} {k i : α → ℕ} (hp : Primrec p) (hk : Primrec k)
    (hi : Primrec i) : Primrec fun a => newTestCode (p a) (k a) (i a) := by
  have n := fst.comp hp
  have t := Primrec.succ.comp n
  exact primrec₂_inf.comp (prim_distinct.comp t hk) (primrec₂_inf.comp
    (prim_equal (nat_add.comp t hk) (nat_add.comp t hi) n)
    (primrec_closeCode.comp hk (primrec_closeCode.comp hk (prim_matrix hp hk hi))))

theorem codes_newTest (n r s : ℕ) (i : Fin k) :
    Codes (n+1+k) (newTestCode (n,r,s) k i) (fun _ G v =>
      let d := fun j : Fin n => v (j.castSucc.castAdd k)
      NewTest G (Set.range d) (d '' row r) (d '' row s)
        (v ((Fin.last n).castAdd k)) i (v ∘ Fin.natAdd (n+1))) :=
  (codes_distinct (n+1) k).inf ((equal (i.natAdd (n+1)) ((Fin.last n).castAdd k)).inf
    (codes_tips n r s i))

def checkAt (p : Input) (k i : ℕ) :=
  let xs := (List.range k).map fun j => p.1+1+j
  FormulaCode.not (closeCode k (FormulaCode.not (FormulaCode.imp
    (newTestCode p k i) (allowCode (p.1+1+k) xs))))

theorem prim_checkAt {p : α → Input} {k i : α → ℕ} (hp : Primrec p) (hk : Primrec k)
    (hi : Primrec i) : Primrec fun a => checkAt (p a) (k a) (i a) := by
  have t := Primrec.succ.comp (fst.comp hp)
  exact primrec_not.comp (primrec_closeCode.comp hk (primrec_not.comp
    (primrec₂_imp.comp (prim_newTest hp hk hi)
      (primrec_allowCode.comp (nat_add.comp t hk)
        (Primrec.list_map (Primrec.list_range.comp hk) (nat_add.comp (t.comp fst) snd).to₂)))))

def AtPosition (G : SimpleGraph V) (d : Fin n → V) (o : V) (r s : ℕ) (i : Fin k) :=
  ∀ c, NewTest G (Set.range d) (d '' row r) (d '' row s) o i c →
    Scheme.answers Auxiliary.lang G k c

theorem codes_checkAt (n r s : ℕ) (i : Fin k) :
    Codes (n+1) (checkAt (n,r,s) k i)
      (fun _ G v => AtPosition G (v ∘ Fin.castSucc) (v (Fin.last n)) r s i) := by
  have args : List.ofFn (Fin.val ∘ (Fin.natAdd (n+1) : Fin k → Fin (n+1+k))) =
      (List.range k).map (fun j => n+1+j) := by
    apply List.ext_getElem (by simp)
    intro j hj hk
    rw [List.getElem_ofFn,List.getElem_map,List.getElem_range]
    rfl
  have a := codes_allow (Fin.natAdd (n+1) : Fin k → Fin (n+1+k))
  rw [args] at a
  refine (EffectiveTests.bind ((codes_newTest n r s i).imp a).not).not.congr ?_
  intro V G v
  simp only [not_exists,not_not,Function.comp_def,Fin.append_left,Fin.append_right]
  rfl


end VCSimpler.FO.TriangleGraph.EffectiveRequests
