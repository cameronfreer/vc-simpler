module

public import VCSimpler.FO.AuxiliaryEffectiveTestsAnswers

/-! # Forward computation of signed tests and the bounded T3 list -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveTests

open TestIndices Encodable
open EffectiveDiagram (key symbolCode)

variable {X : Type} {n : ℕ}

private theorem idxOf_first (x : Fin n → ℕ) (i : Fin n) :
    (List.ofFn x).idxOf (x i) = (firstIndex x i).val := by
  have hm : x i ∈ List.ofFn x := (List.mem_ofFn' x _).mpr ⟨i, rfl⟩
  have hj := List.idxOf_lt_length_of_mem hm
  have he := List.getElem_idxOf hj
  rw [List.getElem_ofFn] at he
  obtain ⟨h₁, h₂⟩ := firstIndex_spec x i
  refine le_antisymm (Nat.le_of_lt_succ ?_) (h₂ _ he)
  apply (List.mem_take_iff_idxOf_lt hm).mp
  have h : (firstIndex x i).val <
      ((List.ofFn x).take ((firstIndex x i).val + 1)).length := by
    rw [List.length_take, List.length_ofFn]
    exact lt_min (Nat.lt_succ_self _) (firstIndex x i).isLt
  exact List.mem_iff_getElem.mpr ⟨_, h, by rw [List.getElem_take, List.getElem_ofFn]; exact h₁⟩

/-- Index each argument by its first occurrence, with the original indices
kept to match the dependent function encoder. -/
def tupleEntries (x : List ℕ) : List (ℕ × ℕ) :=
  (List.range x.length).map fun i => (i, x.idxOf (x.getD i 0))

open Primrec in
theorem primrec_tupleEntries : Primrec tupleEntries :=
  list_map (list_range.comp list_length)
    (snd.pair (list_idxOf.comp ((list_getD 0).comp fst snd) fst)).to₂

theorem tupleEntries_ofFn (x : Fin n → ℕ) :
    tupleEntries (List.ofFn x) = entries (pattern x) := by
  apply List.ext_getElem (by simp [tupleEntries, entries])
  intro i hi hj
  have h : i < (List.ofFn x).length := by simpa [tupleEntries] using hi
  simp only [tupleEntries, entries, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ h, List.getElem_ofFn, idxOf_first]
  rfl

/-- Apply a test to a signed atom in the finite diagram format. The output
is the triangle count and the required distinct initial centers. -/
def tupleTest (b : Bool) (d : EffectiveDiagram.Atom) : ℕ × List ℕ :=
  let l := tupleEntries d.2
  (testLength (d.1.1, Nat.unpair d.1.2, b, l), (fixed l).map fun i => d.2.getD i 0)

open Primrec in
theorem primrec_tupleTest : Primrec₂ tupleTest := by
  have hx : Primrec fun p : Bool × EffectiveDiagram.Atom => tupleEntries p.2.2 :=
    primrec_tupleEntries.comp (snd.comp snd)
  exact ((primrec_testLength.comp ((fst.comp (fst.comp snd)).pair
    ((Primrec.unpair.comp (snd.comp (fst.comp snd))).pair (fst.pair hx)))).pair
    (list_map (primrec_fixed.comp hx)
      ((list_getD 0).comp (snd.comp (snd.comp fst)) snd).to₂)).to₂

private theorem fixed_arguments (x : Fin n → ℕ) :
    ((fixed (entries (pattern x))).map fun i => (List.ofFn x).getD i 0) =
      List.ofFn (arguments x) := by
  let p := pattern x
  rw [fixed_entries, ← Finset.listMap_orderEmbOfFin_finRange _ rfl,
    List.map_map, List.map_map, List.ofFn_eq_map (f := arguments x)]
  apply congrArg (fun f => (List.finRange p.arity).map f)
  funext i
  have hi : (p.position i).val < (List.ofFn x).length := by
    rw [List.length_ofFn]
    exact (p.position i).isLt
  change (List.ofFn x).getD (p.position i).val 0 = x (p.position i)
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

/-- This is the length and tuple used by `TriangleGraph.T2.realize_literal`,
for either sign and with no distinctness requirement on the input. -/
theorem tupleTest_key (e : X ↪ ℕ) (R : lang.Relations n) (b : Bool) (x : Fin n → X) :
    tupleTest b (key e ⟨n, R⟩ x) =
      ((Atom.ofTuple R b x).size, List.ofFn (e ∘ arguments x)) := by
  have hs : Nat.unpair (encode R.val) = symbol R := Nat.unpair_pair _ _
  dsimp only [tupleTest, key, symbolCode]
  rw [hs, tupleEntries_ofFn, fixed_arguments, arguments_map x e.injective,
    List.map_ofFn, pattern_map x e.injective]
  exact Prod.ext (testLength_raw (Atom.ofTuple R b x)) rfl

/-- Add the dependent index column to a proposed first-occurrence map. -/
def indexEntries (x : List ℕ) : List (ℕ × ℕ) :=
  (List.range x.length).map fun i => (i, x.getD i 0)

open Primrec in
theorem primrec_indexEntries : Primrec indexEntries :=
  list_map (list_range.comp list_length) (snd.pair ((list_getD 0).comp fst snd)).to₂

/-- Finite enumeration of the equality patterns needed by a T2 literal.
Enumerate the first-occurrence maps themselves to avoid duplicate tuples. -/
def patterns (n : ℕ) : List (List (ℕ × ℕ)) :=
  ((EffectiveDiagram.tuples n n).map indexEntries).filter checkPattern

open Primrec in
theorem primrec_patterns : Primrec patterns := by
  have hf : Primrec fun l : List (List (ℕ × ℕ)) => l.filter checkPattern := by
    apply (listFilter (Primrec.eq.comp primrec_checkPattern (const true))).of_eq
    intro l
    simp
  exact hf.comp (list_map (EffectiveDiagram.primrec_tuples.comp Primrec.id Primrec.id)
    (primrec_indexEntries.comp snd).to₂)

theorem mem_patterns {l : List (ℕ × ℕ)} :
    l ∈ patterns n ↔ ∃ p : Pattern n, entries p = l := by
  rw [patterns, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hc⟩
    exact checkPattern_iff.mp ⟨by simp [indexEntries, (EffectiveDiagram.mem_tuples.mp hx).1], hc⟩
  · rintro ⟨p, rfl⟩
    refine ⟨⟨List.ofFn (Fin.val ∘ p.first), ?_, ?_⟩,
      (checkPattern_iff.mpr ⟨p, rfl⟩).2⟩
    · apply EffectiveDiagram.mem_tuples.mpr
      refine ⟨List.length_ofFn, ?_⟩
      intro i hi
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hi
      exact (p.first j).isLt
    · apply List.ext_getElem (by simp [indexEntries, entries])
      intro i hi hj
      have h : i < (List.ofFn (Fin.val ∘ p.first)).length := by simpa [indexEntries] using hi
      simp only [indexEntries, entries, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ h, List.getElem_ofFn]
      rfl

/-- All lengths paired with their guards for the chosen symbol and sign. -/
def lengthsFor (s : EffectiveDiagram.Symbol) (b : Bool) : List (ℕ × List (ℕ × ℕ)) :=
  (patterns s.1).map fun l => (testLength (s.1, Nat.unpair s.2, b, l), l)

open Primrec in
theorem primrec_lengthsFor : Primrec₂ lengthsFor :=
  (list_map (primrec_patterns.comp (fst.comp fst)) (to₂
    ((primrec_testLength.comp ((fst.comp (fst.comp fst)).pair
      ((Primrec.unpair.comp (snd.comp (fst.comp fst))).pair
        ((snd.comp fst).pair snd)))).pair snd))).to₂

theorem mem_lengthsFor (R : lang.Relations n) (b : Bool) {k : ℕ} {l : List (ℕ × ℕ)} :
    (k, l) ∈ lengthsFor (symbolCode ⟨n, R⟩) b ↔
      ∃ p : Pattern n, (Atom.mk n R b p).size = k ∧ entries p = l := by
  have hs : Nat.unpair (encode R.val) = symbol R := Nat.unpair_pair _ _
  simp only [lengthsFor, symbolCode, List.mem_map, hs, Prod.mk.injEq]
  constructor
  · rintro ⟨l, hl, hk, rfl⟩
    obtain ⟨p, rfl⟩ := mem_patterns.mp hl
    exact ⟨p, (testLength_raw (Atom.mk n R b p)).symm.trans hk, rfl⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨_, mem_patterns.mpr ⟨p, rfl⟩, testLength_raw (Atom.mk n R b p), rfl⟩

/-- Enumerate the used lengths up to the number of available centers,
including the signed literal with its argument positions for each length. -/
def through (m : ℕ) : List (ℕ × Bool × EffectiveDiagram.Atom) :=
  (List.range (m + 1)).filterMap fun k => (literalAt k).map (Prod.mk k)

open Primrec in
theorem primrec_through : Primrec through :=
  listFilterMap (list_range.comp succ)
    (option_map (primrec_literalAt.comp snd) ((snd.comp fst).pair snd).to₂).to₂

theorem mem_through {m k : ℕ} {b : Bool} {d : EffectiveDiagram.Atom} :
    (k, b, d) ∈ through m ↔ k ≤ m ∧ ∃ a : Atom lang, a.size = k ∧ a.sign = b ∧
      (symbolCode ⟨a.n, a.symbol⟩, List.ofFn (Fin.val ∘ a.slots)) = d := by
  simp only [through, List.mem_filterMap, List.mem_range, Nat.lt_succ_iff,
    Option.map_eq_some_iff, Prod.mk.injEq]
  rw [← literalAt_iff]
  constructor
  · rintro ⟨i, hi, u, hu, rfl, rfl⟩
    exact ⟨hi, hu⟩
  · rintro ⟨hk, hl⟩
    exact ⟨k, hk, _, hl, rfl, rfl⟩

end VCSimpler.FO.Auxiliary.EffectiveTests
