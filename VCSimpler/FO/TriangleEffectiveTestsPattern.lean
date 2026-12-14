module

public import VCSimpler.FO.TriangleEffectiveTestsEdges

/-! # Compiling a padded triangle pattern -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open TrianglePattern
open GraphValidity (edgeCode equalCode prim_edge prim_equal)
open Auxiliary.EffectiveAge (conjCode primrec_conjCode)
open FormulaCode (primrec₂_inf primrec_not)
open Primrec (const nat_add nat_mul fst snd)

variable {α : Type} [Primcodable α] {n k : ℕ} {V : Type}

def atSlot (n i t : ℕ) := n + (t + 7 * i)

def slot (n : ℕ) (i : Fin k) (t : Fin 7) : Fin (n + k * 7) :=
  Fin.natAdd n (finProdFinEquiv (i, t))

theorem prim_slot {n i t : α → ℕ} (hn : Primrec n) (hi : Primrec i) (ht : Primrec t) :
    Primrec fun x => atSlot (n x) (i x) (t x) :=
  nat_add.comp hn (nat_add.comp ht (nat_mul.comp (const 7) hi))

def roleCode (n k i : ℕ) : ℕ :=
  let a := atSlot n i
  let m := n + k * 7
  FormulaCode.inf (triCode m (a 0) (a 1) (a 2))
    (ownerCode m (a 0) (a 3) (a 4) (a 5) (a 6))

theorem prim_role {n k i : α → ℕ} (hn : Primrec n) (hk : Primrec k) (hi : Primrec i) :
    Primrec fun x => roleCode (n x) (k x) (i x) := by
  have m := nat_add.comp hn (nat_mul.comp hk (const 7))
  have a (t : ℕ) := prim_slot hn hi (const t)
  exact primrec₂_inf.comp (prim_tri m (a 0) (a 1) (a 2))
    (prim_owner m (a 0) (a 3) (a 4) (a 5) (a 6))

theorem codes_role (n : ℕ) (i : Fin k) :
    Codes (n + k * 7) (roleCode n k i) (fun _ G v => Witness G (v ∘ slot n i)) :=
  let a := slot n i
  (codes_tri (a 0) (a 1) (a 2)).inf (codes_owner (a 0) (a 3) (a 4) (a 5) (a 6))

def pairCode (n k i j : ℕ) : ℕ :=
  let a := atSlot n i
  let b := atSlot n j
  let m := n + k * 7
  if i = j then FormulaCode.top m else
    FormulaCode.inf (FormulaCode.not (equalCode m (a 0) (b 0)))
      (linksCode (decide (TrianglePattern.Adj k i j))
        (edgeCode m (a 1) (b 1)) (edgeCode m (a 1) (b 2))
        (edgeCode m (a 2) (b 1)) (edgeCode m (a 2) (b 2)))

theorem prim_pair {n k i j : α → ℕ} (hn : Primrec n) (hk : Primrec k)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => pairCode (n x) (k x) (i x) (j x) := by
  have m := nat_add.comp hn (nat_mul.comp hk (const 7))
  have a (t : ℕ) := prim_slot hn hi (const t)
  have b (t : ℕ) := prim_slot hn hj (const t)
  have e (r t : ℕ) := prim_edge m (a r) (b t)
  exact Primrec.ite (Primrec.eq.comp hi hj) (FormulaCode.primrec_top.comp m)
    (primrec₂_inf.comp (primrec_not.comp (prim_equal m (a 0) (b 0)))
      (prim_links (prim_single hk hi hj).decide (e 1 1) (e 1 2) (e 2 1) (e 2 2)))

def Pair (G : SimpleGraph V) (w : Fin k → Fin 7 → V) (i j : Fin k) :=
  i ≠ j → w i 0 ≠ w j 0 ∧ Links (Single i j)
    {z | G.Adj (w i 1) z} {z | G.Adj (w i 2) z} (w j 1) (w j 2)

theorem codes_pair (n : ℕ) (i j : Fin k) :
    Codes (n + k * 7) (pairCode n k i j) (fun _ G v => Pair G (fun l => v ∘ slot n l) i j) := by
  unfold pairCode
  dsimp only
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (top _).congr fun _ _ _ => by simp [Pair]
  rw [ite_eq_right (fun e => h (Fin.ext e))]
  let a := slot n i
  let b := slot n j
  have links := codes_links (x := b 1) (y := b 2)
    (A := fun _ G v => {z | G.Adj (v (a 1)) z})
    (B := fun _ G v => {z | G.Adj (v (a 2)) z})
    (TrianglePattern.Adj k i j) (adj (a 1) (b 1)) (adj (a 1) (b 2))
      (adj (a 2) (b 1)) (adj (a 2) (b 2))
  exact ((equal (a 0) (b 0)).not.inf links).congr fun _ _ _ => (imp_iff_right h).symm

def patternCode (n k : ℕ) : ℕ :=
  FormulaCode.inf (conjCode (n + k * 7) k (roleCode n k))
    (conjCode (n + k * 7) k fun i => conjCode (n + k * 7) k (pairCode n k i))

theorem primrec_patternCode : Primrec₂ patternCode := by
  have hm : Primrec fun x : ℕ × ℕ => x.1 + x.2 * 7 :=
    nat_add.comp fst (nat_mul.comp snd (const 7))
  have pairs : Primrec fun x : (ℕ × ℕ) × ℕ =>
      conjCode (x.1.1 + x.1.2 * 7) x.1.2 (pairCode x.1.1 x.1.2 x.2) :=
    primrec_conjCode (hm.comp fst) (snd.comp fst)
      (prim_pair (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)) (snd.comp fst) snd).to₂
  exact (primrec₂_inf.comp (primrec_conjCode hm snd
    (prim_role (fst.comp fst) (snd.comp fst) snd).to₂) (primrec_conjCode hm snd pairs.to₂)).to₂

def Staged (G : SimpleGraph V) (w : Fin k → Fin 7 → V) :=
  (∀ i, Witness G (w i)) ∧ ∀ i j, Pair G w i j

theorem codes_pattern (n k : ℕ) : Codes (n + k * 7) (patternCode n k)
    (fun _ G v => Staged G (fun i => v ∘ slot n i)) :=
  (codes_conj _ (fun i : Fin k => fun _ G v => Witness G (v ∘ slot n i))
    (codes_role n)).inf
      (codes_conj _ (fun i : Fin k => fun _ G v => ∀ j, Pair G (fun l => v ∘ slot n l) i j)
        fun i => codes_conj _ (fun j => fun _ G v => Pair G (fun l => v ∘ slot n l) i j)
          (codes_pair n i))

theorem Staged.pattern {G : SimpleGraph V} {w : Fin k → Fin 7 → V} (h : Staged G w) :
    Pattern G (fun i => w i 0) (fun i => w i 1) (fun i => w i 2) :=
  ⟨fun i j e => Classical.byContradiction fun ne => (h.2 i j ne).1 e,
    fun i => ⟨(h.1 i).owner, (h.1 i).1⟩, fun i j ne => (h.2 i j ne).2⟩

theorem stage {G : SimpleGraph V} {c a b : Fin k → V} (h : Pattern G c a b) :
    ∃ w : Fin (k * 7) → V, Staged G (fun i t => w (finProdFinEquiv (i,t))) ∧
      ∀ i, w (finProdFinEquiv (i, 0)) = c i := by
  choose p q s t hw using fun i => (h.2.1 i).1
  let z (i : Fin k) : Fin 7 → V := ![c i,a i,b i,p i,q i,s i,t i]
  refine ⟨Function.uncurry z ∘ finProdFinEquiv.symm, ?_⟩
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Function.uncurry_apply_pair]
  exact ⟨⟨fun i => ⟨(h.2.1 i).2, hw i⟩, fun i j ne => ⟨h.1.ne ne, h.2.2 i j ne⟩⟩,
    fun _ => rfl⟩

end VCSimpler.FO.TriangleGraph.EffectiveTests
