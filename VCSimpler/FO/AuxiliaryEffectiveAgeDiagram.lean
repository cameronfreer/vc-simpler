module

public import VCSimpler.FO.AuxiliaryEffectiveAgeSyntax
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Uniform induced graph diagrams

An input is a vertex count and a bit mask. For distinct vertices the
bit at the pairing of their increasing enumeration records adjacency.
Unused bits do not matter. Every input, including a graph of size
zero, has a well-formed existential sentence.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveAge

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph

variable {n : ℕ} {V : Type}

def bit (s i j : ℕ) : Bool := s.testBit (Nat.pair (min i j) (max i j))

def graph (p : ℕ × ℕ) : SimpleGraph (Fin p.1) where
  Adj i j := i ≠ j ∧ bit p.2 i j = true
  symm := by
    constructor
    rintro i j ⟨h, b⟩
    exact ⟨h.symm, by simpa only [bit, min_comm j.val i.val, max_comm j.val i.val] using b⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Produce a mask directly from a decidable adjacency matrix. -/
def mask (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2
  ∑ k ∈ pairs.image (fun p => Nat.pair p.1.val p.2.val), 2 ^ k

theorem test_mask (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    (mask G).testBit (Nat.pair i j) = true ↔ G.Adj i j := by
  simp only [mask, Nat.testBit_sum_two_pow, decide_eq_true_eq, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a,b⟩,h,e⟩
    have eq := congrArg Nat.unpair e
    simp only [Nat.unpair_pair, Prod.mk.injEq] at eq
    exact (Fin.ext eq.1 : a = i) ▸ (Fin.ext eq.2 : b = j) ▸ h
  · exact fun h => ⟨(i,j),h,rfl⟩

theorem graph_mask (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graph (n, mask G) = G := by
  ext i j
  change i ≠ j ∧ bit (mask G) i j = true ↔ G.Adj i j
  unfold bit
  rcases le_total i.val j.val with h | h
  · rw [min_eq_left h, max_eq_right h, test_mask]
    exact and_iff_right_of_imp fun a => a.ne
  · rw [min_eq_right h, max_eq_left h, test_mask, G.adj_comm]
    exact and_iff_right_of_imp fun a => a.ne

def cell (s : ℕ) (i j : Fin n) : Form n :=
  if i.val = j.val then ⊤ else
    (same i j).not ⊓ (if bit s i j then GraphValidity.edge i j else (GraphValidity.edge i j).not)

def matrix (p : ℕ × ℕ) : Form p.1 :=
  conj fun i : Fin p.1 => conj fun j : Fin p.1 => cell p.2 i j

def sentence (p : ℕ × ℕ) : lang.Sentence := (matrix p).exs

theorem realize_cell (G : SimpleGraph V) (s : ℕ) (v : Fin n → V) (i j : Fin n) :
    letI := model G
    (cell s i j).Realize default v ↔
      (v i = v j → i = j) ∧ (G.Adj (v i) (v j) ↔ (graph (n,s)).Adj i j) := by
  let := model G
  have e : (same i j).Realize default v ↔ v i = v j := Iff.rfl
  have a : (GraphValidity.edge i j).Realize default v ↔ G.Adj (v i) (v j) := Iff.rfl
  by_cases h : i = j
  · subst j
    simp [cell]
  have ne : i.val ≠ j.val := fun he => h (Fin.ext he)
  change _ ↔ _ ∧ (_ ↔ i ≠ j ∧ bit s i j = true)
  by_cases b : bit s i j = true <;>
    simp [cell, ne, b, e, a, h]

theorem realize_matrix (G : SimpleGraph V) (p : ℕ × ℕ) (v : Fin p.1 → V) :
    letI := model G
    (matrix p).Realize default v ↔
      Function.Injective v ∧ ∀ i j, G.Adj (v i) (v j) ↔ (graph p).Adj i j := by
  let := model G
  simp only [matrix, realize_conj, realize_cell]
  exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩,
    fun ⟨inj, adj⟩ i j => ⟨fun h => inj h, adj i j⟩⟩

theorem realize_sentence (G : SimpleGraph V) (p : ℕ × ℕ) :
    letI := model G
    V ⊨ sentence p ↔ Nonempty (graph p ↪g G) := by
  let := model G
  simp only [sentence, Sentence.Realize, BoundedFormula.realize_exs, realize_matrix]
  exact ⟨fun ⟨v, inj, a⟩ => ⟨⟨⟨v,inj⟩,fun {i j} => a i j⟩⟩,
    fun ⟨f⟩ => ⟨f, f.injective, fun _ _ => f.map_rel_iff⟩⟩

def cellCode (n s i j : ℕ) : ℕ :=
  if i = j then FormulaCode.top n else
    FormulaCode.inf (FormulaCode.not (GraphValidity.equalCode n i j))
      (if bit s i j then GraphValidity.edgeCode n i j
       else FormulaCode.not (GraphValidity.edgeCode n i j))

def matrixCode (p : ℕ × ℕ) : ℕ :=
  conjCode p.1 p.1 fun i => conjCode p.1 p.1 (cellCode p.1 p.2 i)

/-- The reduction to the TauCeti sentence code. -/
def sentenceCode (p : ℕ × ℕ) : ℕ := closeCode p.1 (matrixCode p)

theorem code_cell (s : ℕ) (i j : Fin n) : (cell s i j).code = cellCode n s i j := by
  unfold cell cellCode
  split_ifs <;> simp only [BoundedFormula.code_top, BoundedFormula.code_inf,
    BoundedFormula.code_not, same, GraphValidity.code_equal, GraphValidity.code_edge]

theorem code_matrix (p : ℕ × ℕ) : (matrix p).code = matrixCode p :=
  code_conj _ _ fun _ => code_conj _ _ fun _ => code_cell _ _ _

theorem code_sentence (p : ℕ × ℕ) : (sentence p).code = sentenceCode p := by
  rw [sentence, code_exs, code_matrix, sentenceCode]

theorem primrec_cellCode {α : Type} [Primcodable α] {n s i j : α → ℕ}
    (hn : Primrec n) (hs : Primrec s) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => cellCode (n x) (s x) (i x) (j x) := by
  have b : Primrec fun x => bit (s x) (i x) (j x) :=
    Primrec.nat_testBit.comp hs (Primrec₂.natPair.comp
      (Primrec.nat_min.comp hi hj) (Primrec.nat_max.comp hi hj))
  have a := GraphValidity.prim_edge hn hi hj
  exact Primrec.ite (Primrec.eq.comp hi hj) (FormulaCode.primrec_top.comp hn)
    (FormulaCode.primrec₂_inf.comp
      (FormulaCode.primrec_not.comp (GraphValidity.prim_equal hn hi hj))
      (Primrec.ite (Primrec.eq.comp b (.const true)) a (FormulaCode.primrec_not.comp a)))

theorem primrec_matrixCode : Primrec matrixCode := by
  let f (p : ℕ × ℕ) (i : ℕ) := conjCode p.1 p.1 (cellCode p.1 p.2 i)
  have h : Primrec₂ f := by
    change Primrec fun a : (ℕ × ℕ) × ℕ => f a.1 a.2
    exact primrec_conjCode (f := fun a : (ℕ × ℕ) × ℕ => cellCode a.1.1 a.1.2 a.2)
      (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)
      (primrec_cellCode (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact primrec_conjCode Primrec.fst Primrec.fst h

theorem primrec_sentenceCode : Primrec sentenceCode :=
  primrec_closeCode.comp Primrec.fst primrec_matrixCode

theorem primrec_sentence : Primrec fun p => (sentence p).code :=
  primrec_sentenceCode.of_eq fun p => (code_sentence p).symm

end VCSimpler.FO.Auxiliary.EffectiveAge
