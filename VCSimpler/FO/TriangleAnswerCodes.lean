module

public import VCSimpler.FO.TriangleEffectiveRequestsRows

/-! # Coding the conclusion of a T3 request

The two witnesses occupy the final two bound slots. Adjacency depends on
membership in the image of each row, so repeated old tips are allowed.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveRequests

open TauCeti EffectiveTests
open GraphValidity (edgeCode prim_edge)
open Auxiliary.EffectiveAge (conjCode primrec_conjCode closeCode primrec_closeCode)
open FormulaCode (primrec₂_inf primrec₂_iff primrec_not)
open Primrec (const fst snd)

variable {α : Type} [Primcodable α] {n m : ℕ}

/-- Check a proposed pair of tips in any ambient list starting with the old tips. -/
def answerMatrixCode (m n o x y a b : ℕ) :=
  FormulaCode.inf (triCode m o x y)
    (FormulaCode.inf (FormulaCode.not (listedCode m n x))
      (FormulaCode.inf (FormulaCode.not (listedCode m n y))
        (conjCode m n fun i => FormulaCode.inf
          (FormulaCode.iff (edgeCode m x i) (rowCode m n a i))
          (FormulaCode.iff (edgeCode m y i) (rowCode m n b i)))))

theorem prim_answerMatrix {m n o x y a b : α → ℕ} (hm : Primrec m) (hn : Primrec n)
    (ho : Primrec o) (hx : Primrec x) (hy : Primrec y) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun t => answerMatrixCode (m t) (n t) (o t) (x t) (y t) (a t) (b t) := by
  have side {u r : α → ℕ} (hu : Primrec u) (hr : Primrec r) :=
    primrec₂_iff.comp (prim_edge (hm.comp fst) (hu.comp fst) (snd (β := ℕ)))
      (prim_row (hm.comp fst) (hn.comp fst) (hr.comp fst) snd)
  exact primrec₂_inf.comp (prim_tri hm ho hx hy)
    (primrec₂_inf.comp (primrec_not.comp (prim_listed hm hn hx))
      (primrec₂_inf.comp (primrec_not.comp (prim_listed hm hn hy))
        (primrec_conjCode hm hn (primrec₂_inf.comp (side hx ha) (side hy hb)).to₂)))

theorem codes_answerMatrix (d : Fin n → Fin m) (hd : ∀ i, (d i).val = i.val)
    (o x y : Fin m) (a b : ℕ) :
    Codes m (answerMatrixCode m n o x y a b) (fun _ G v =>
      let u := v ∘ d
      Tri G (v o) (v x) (v y) ∧ v x ∉ Set.range u ∧ v y ∉ Set.range u ∧
        ∀ z ∈ Set.range u, (G.Adj (v x) z ↔ z ∈ u '' row a) ∧
          (G.Adj (v y) z ↔ z ∈ u '' row b)) := by
  refine (codes_tri o x y).inf ((codes_listed d hd x).not.inf
    ((codes_listed d hd y).not.inf ?_))
  refine (codes_conj _ (fun i : Fin n => fun _ G v =>
    (G.Adj (v x) (v (d i)) ↔ v (d i) ∈ (v ∘ d) '' row a) ∧
    (G.Adj (v y) (v (d i)) ↔ v (d i) ∈ (v ∘ d) '' row b)) ?_).congr ?_
  · intro i
    have h := ((adj x (d i)).iff (codes_row d hd a (d i))).inf
      ((adj y (d i)).iff (codes_row d hd b (d i)))
    rw [hd] at h
    exact h
  · intro V G v
    rw [Set.forall_mem_range]
    rfl

/-- Bind the fresh tips after the old list and its proposed center. -/
def answerCode (n a b : ℕ) :=
  closeCode 2 (answerMatrixCode (n+1+2) n n (n+1) (n+1+1) a b)

theorem prim_answer {n a b : α → ℕ} (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun t => answerCode (n t) (a t) (b t) := by
  have m := Primrec.succ.comp hn
  exact primrec_closeCode.comp (const 2)
    (prim_answerMatrix (Primrec.nat_add.comp m (const 2)) hn hn m (Primrec.succ.comp m) ha hb)

theorem codes_answer (n a b : ℕ) :
    Codes (n+1) (answerCode n a b) (fun _ G v =>
      let d := v ∘ Fin.castSucc
      ∃ x y, Tri G (v (Fin.last n)) x y ∧ x ∉ Set.range d ∧ y ∉ Set.range d ∧
        ∀ z ∈ Set.range d, (G.Adj x z ↔ z ∈ d '' row a) ∧ (G.Adj y z ↔ z ∈ d '' row b)) := by
  let d := fun i : Fin n => i.castSucc.castAdd 2
  let u := Fin.natAdd (n+1) (m := 2)
  refine (EffectiveTests.bind (n := n+1) (m := 2)
    (codes_answerMatrix d (fun _ => rfl) ((Fin.last n).castAdd 2) (u 0) (u 1) a b)).congr ?_
  intro V G v
  simp only [u,d,Function.comp_def,Fin.append_left,Fin.append_right]
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,h⟩,fun ⟨x,y,h⟩ => ⟨![x,y],h⟩⟩

end VCSimpler.FO.TriangleGraph.EffectiveRequests
