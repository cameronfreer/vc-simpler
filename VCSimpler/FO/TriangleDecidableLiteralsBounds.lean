module

public import VCSimpler.FO.TriangleEffectiveTestsExclusive

/-! # Recovering symbol bounds from a triangle literal

Each guarded disjunct has seven existential binders per triangle. The number
of triangles already dominates both coordinates of the symbol, since the
serial number of the test encodes the arity and the relation.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language TauCeti Encodable
open Auxiliary.EffectiveDiagram (Symbol symbolCode tuples)
open Auxiliary.EffectiveTests (entries mem_lengthsFor size_eq)
open TestIndices (Atom)

namespace LiteralBounds

private theorem encode_append (l m : List ℕ) :
    encode l ≤ encode (l ++ m) ∧ encode m ≤ encode (l ++ m) := by
  induction l with
  | nil => exact ⟨Nat.zero_le _, le_rfl⟩
  | cons a l ih =>
    rw [List.cons_append, encode_list_cons, encode_list_cons]
    have mono : StrictMono (Nat.pair (encode a)) := fun _ _ h => Nat.pair_lt_pair_right _ h
    exact ⟨Nat.succ_le_succ (mono.monotone ih.1),
      (ih.2.trans (Nat.right_le_pair ..)).trans (Nat.le_succ _)⟩

theorem imp (x y : ℕ) :
    x.unpair.2 ≤ (FormulaCode.imp x y).unpair.2 ∧
    y.unpair.2 ≤ (FormulaCode.imp x y).unpair.2 := by
  rw [FormulaCode.imp_def, Nat.unpair_pair, encode_list_cons]
  have h := encode_append (Denumerable.ofNat (List ℕ) x.unpair.2)
    (Denumerable.ofNat (List ℕ) y.unpair.2)
  rw [Denumerable.encode_ofNat, Denumerable.encode_ofNat] at h
  exact ⟨(h.1.trans (Nat.right_le_pair ..)).trans (Nat.le_succ _),
    (h.2.trans (Nat.right_le_pair ..)).trans (Nat.le_succ _)⟩

theorem neg (x : ℕ) : x.unpair.2 ≤ (FormulaCode.not x).unpair.2 := by
  rw [FormulaCode.not_def]
  exact (imp x _).1

theorem all (x : ℕ) : x.unpair.2 < (FormulaCode.all x).unpair.2 := by
  rw [FormulaCode.all_def, Nat.unpair_pair, encode_list_cons, Denumerable.encode_ofNat]
  exact Nat.lt_succ_of_le (Nat.right_le_pair ..)

theorem ex (x : ℕ) : x.unpair.2 < (FormulaCode.ex x).unpair.2 := by
  rw [FormulaCode.ex_def]
  exact ((neg x).trans_lt (all _)).trans_le (neg _)

theorem close (n x : ℕ) : n ≤ (Auxiliary.EffectiveAge.closeCode n x).unpair.2 := by
  unfold Auxiliary.EffectiveAge.closeCode
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans_lt (ex _)

theorem disjunct {x : ℕ} {xs : List ℕ} (n : ℕ) (hx : x ∈ xs) :
    x.unpair.2 ≤ (disjoin n xs).unpair.2 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [disjoin, List.foldr_cons, FormulaCode.sup_def]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact (neg _).trans (imp _ _).1
    · exact (ih hm).trans (imp _ _).2

private theorem size_bounds (a : Atom Auxiliary.lang) :
    a.n ≤ a.size ∧ encode a.symbol.val ≤ a.size := by
  rw [size_eq]
  have hs : a.serial = Nat.pair a.n
      (Nat.pair (encode a.symbol.val) (encode (a.sign, a.pattern))) := rfl
  rw [hs]
  exact ⟨(Nat.left_le_pair ..).trans (Nat.le_add_right ..),
    ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..)).trans (Nat.le_add_right ..)⟩

end LiteralBounds

/-- A single equality pattern suffices, independently of the sign or the
arguments supplied to the test. -/
theorem literal_bounds_of_symbol (n : ℕ) (b : Bool) {r : Symbol} (x : List ℕ)
    (hr : r ∈ symbols) :
    r.1 ≤ (literal n b (r,x)).unpair.2 ∧ r.2 ≤ (literal n b (r,x)).unpair.2 := by
  obtain ⟨k,R,rfl⟩ := mem_symbols.mp hr
  let p := TestIndices.pattern (id : Fin k → Fin k)
  let a : Atom Auxiliary.lang := ⟨k,R,b,p⟩
  have h : a.size ≤ (literal n b (symbolCode ⟨k,R⟩,x)).unpair.2 := by
    unfold literal
    refine le_trans ?_ (LiteralBounds.disjunct n
      (List.mem_map.mpr ⟨(a.size,entries p),(mem_lengthsFor R b).mpr ⟨p,rfl,rfl⟩,rfl⟩))
    exact (show a.size ≤ a.size * 7 by omega).trans (LiteralBounds.close _ _)
  obtain ⟨h₁,h₂⟩ := LiteralBounds.size_bounds a
  exact ⟨h₁.trans h,h₂.trans h⟩

theorem literal_bounds {n : ℕ} {r : Symbol} {x : List ℕ}
    (hr : r ∈ symbols) (_hx : x ∈ tuples n r.1) :
    r.1 ≤ (literal n true (r,x)).unpair.2 ∧ r.2 ≤ (literal n true (r,x)).unpair.2 :=
  literal_bounds_of_symbol n true x hr

end VCSimpler.FO.TriangleGraph.EffectiveTests
