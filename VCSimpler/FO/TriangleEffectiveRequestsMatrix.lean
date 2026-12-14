module

public import VCSimpler.FO.TriangleEffectiveRequestsLinks

/-! # A matrix for a test completed by the proposed triangle -/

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

/-- Number of old tips and the masks for the two proposed neighborhoods. -/
abbrev Input := ℕ × ℕ × ℕ

def grid (m n : ℕ) (f : ℕ → ℕ → ℕ) :=
  conjCode m n fun i => conjCode m n (f i)

theorem prim_grid {m n : α → ℕ} {f : α → ℕ → ℕ → ℕ}
    (hm : Primrec m) (hn : Primrec n)
    (hf : Primrec fun p : (α × ℕ) × ℕ => f p.1.1 p.1.2 p.2) :
    Primrec fun a => grid (m a) (n a) (f a) :=
  primrec_conjCode hm hn (primrec_conjCode (hm.comp fst) (hn.comp fst) hf.to₂).to₂

theorem codes_grid (f : ℕ → ℕ → ℕ) (R : Fin n → Fin n → Sem m)
    (h : ∀ i j : Fin n, Codes m (f i j) (R i j)) :
    Codes m (grid m n f) (fun V G v => ∀ i j, R i j V G v) :=
  codes_conj _ (fun i => fun V G v => ∀ j, R i j V G v) fun i => codes_conj _ (R i) (h i)

/-- The variable blocks are the old tips, the proposed center, all test centers,
the first tips and the second tips. Tip slots at the proposed position are unused. -/
def matrix (p : Input) (k i : ℕ) : ℕ :=
  let t := p.1 + 1
  let m := t + k + k + k
  FormulaCode.inf
    (conjCode m k fun j => oldCode m p.1 p.2.1 p.2.2 k i j (t+j) (t+k+j) (t+k+k+j))
    (grid m k fun j l => crossCode m k i j l (t+k+j) (t+k+k+j) (t+k+l) (t+k+k+l))

theorem prim_matrix {p : α → Input} {k i : α → ℕ} (hp : Primrec p)
    (hk : Primrec k) (hi : Primrec i) :
    Primrec fun a => matrix (p a) (k a) (i a) := by
  have n := fst.comp hp
  have t := Primrec.succ.comp n
  have x := nat_add.comp t hk
  have y := nat_add.comp x hk
  have m := nat_add.comp y hk
  have a := prim_old (m.comp fst) (n.comp fst) ((fst.comp (snd.comp hp)).comp fst)
    ((snd.comp (snd.comp hp)).comp fst) (hk.comp fst) (hi.comp fst) snd
    (nat_add.comp (t.comp fst) snd) (nat_add.comp (x.comp fst) snd)
    (nat_add.comp (y.comp fst) snd)
  exact primrec₂_inf.comp (primrec_conjCode m hk a.to₂)
    (prim_grid m hk (prim_cross (m.comp (fst.comp fst)) (hk.comp (fst.comp fst))
      (hi.comp (fst.comp fst)) (snd.comp fst) snd
      (nat_add.comp (x.comp (fst.comp fst)) (snd.comp fst))
      (nat_add.comp (y.comp (fst.comp fst)) (snd.comp fst))
      (nat_add.comp (x.comp (fst.comp fst)) snd)
      (nat_add.comp (y.comp (fst.comp fst)) snd)))

def Matrix (G : SimpleGraph V) (d : Fin n → V) (r s : ℕ) (i : Fin k)
    (c a b : Fin k → V) :=
  (∀ j, Old G d r s i j (c j) (a j) (b j)) ∧
    ∀ j l, Cross G i j l (a j) (b j) (a l) (b l)

def oldSlot (k : ℕ) (j : Fin n) : Fin (n+1+k+k+k) :=
  ((j.castSucc.castAdd k).castAdd k).castAdd k

def centerSlot (n : ℕ) (j : Fin k) : Fin (n+1+k+k+k) :=
  ((j.natAdd (n+1)).castAdd k).castAdd k

def firstSlot (n : ℕ) (j : Fin k) : Fin (n+1+k+k+k) :=
  (j.natAdd (n+1+k)).castAdd k

def secondSlot (n : ℕ) (j : Fin k) : Fin (n+1+k+k+k) :=
  j.natAdd (n+1+k+k)

theorem codes_matrix (n r s : ℕ) (i : Fin k) :
    Codes (n+1+k+k+k) (matrix (n,r,s) k i) (fun _ G v =>
      Matrix G (v ∘ oldSlot k) r s i (v ∘ centerSlot n) (v ∘ firstSlot n) (v ∘ secondSlot n)) := by
  unfold matrix
  dsimp only
  exact (codes_conj _ (fun j : Fin k => fun _ G v =>
      Old G (v ∘ oldSlot k) r s i j (v (centerSlot n j)) (v (firstSlot n j)) (v (secondSlot n j)))
      (fun j => codes_old (oldSlot k) (fun _ => rfl) r s i j
        (centerSlot n j) (firstSlot n j) (secondSlot n j))).inf
    (codes_grid _ (fun j l : Fin k => fun _ G v =>
      Cross G i j l (v (firstSlot n j)) (v (secondSlot n j))
        (v (firstSlot n l)) (v (secondSlot n l)))
      (fun j l => codes_cross i j l (firstSlot n j) (secondSlot n j)
        (firstSlot n l) (secondSlot n l)))

theorem codes_tips (n r s : ℕ) (i : Fin k) :
    Codes (n+1+k) (closeCode k (closeCode k (matrix (n,r,s) k i)))
      (fun _ G v => ∃ a b, Matrix G (fun j : Fin n => v (j.castSucc.castAdd k))
        r s i (v ∘ Fin.natAdd (n+1)) a b) := by
  refine (EffectiveTests.bind (EffectiveTests.bind (codes_matrix n r s i))).congr ?_
  intro V G v
  simp only [Function.comp_def,oldSlot,centerSlot,firstSlot,secondSlot,
    Fin.append_left,Fin.append_right]


end VCSimpler.FO.TriangleGraph.EffectiveRequests
