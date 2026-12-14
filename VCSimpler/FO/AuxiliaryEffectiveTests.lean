module

public import VCSimpler.FO.AuxiliaryEffectiveTestsSymbols
public import Mathlib.Computability.RE
public import Mathlib.Data.List.GetD

/-! # Effective enumeration and recognition of triangle tests

The dependent function encoder used in `TestIndices` records the index
alongside its first occurrence. Retaining both coordinates makes the
ordinary product and list codes agree exactly with the serial numbers.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveTests

open TestIndices Encodable

/-- Raw arity, (level, stock tag), sign, and indexed first occurrences. -/
abbrev Raw := ℕ × (ℕ × ℕ) × Bool × List (ℕ × ℕ)

def entries {n : ℕ} (p : Pattern n) : List (ℕ × ℕ) :=
  List.ofFn fun i => (i.val, (p.first i).val)

def raw (a : Atom lang) : Raw :=
  (a.n, symbol a.symbol, a.sign, entries a.pattern)

private theorem encode_entries {n : ℕ} (p : Pattern n) : encode p = encode (entries p) := by
  let f := fun i : Fin n => (⟨i, p.first i⟩ : Σ _ : Fin n, Fin n)
  change encode (List.Vector.ofFn f).toList = _
  rw [List.Vector.toList_ofFn]
  let g := fun u : (Σ _ : Fin n, Fin n) => (u.1.val, u.2.val)
  change _ = encode (List.ofFn (g ∘ f))
  rw [← List.map_ofFn]
  generalize List.ofFn f = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, encode_list_cons, encode_list_cons, ih]
    rfl

theorem encode_raw (a : Atom lang) : encode (raw a) = a.serial := by
  change Nat.pair a.n (Nat.pair (encode a.symbol)
    (Nat.pair (encode a.sign) (encode (entries a.pattern)))) = _
  rw [← encode_entries]
  rfl

/-- The forward assignment of lengths on valid raw data. -/
def testLength (r : Raw) := encode r + 7

theorem primrec_testLength : Primrec testLength :=
  Primrec.nat_add.comp Primrec.encode (Primrec.const 7)

theorem testLength_raw (a : Atom lang) : testLength (raw a) = a.size := by
  rw [testLength, encode_raw, size_eq]

def first (l : List (ℕ × ℕ)) (i : ℕ) := (l.getD i (0, 0)).2

theorem primrec_first : Primrec₂ first :=
  (Primrec.snd.comp ((Primrec.list_getD (0, 0)).comp Primrec.fst Primrec.snd)).to₂

private theorem get_entries {n : ℕ} (p : Pattern n) (i : Fin n) :
    (entries p).getD i.val (0, 0) = (i.val, (p.first i).val) := by
  rw [entries, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem first_entries {n : ℕ} (p : Pattern n) (i : Fin n) :
    first (entries p) i.val = (p.first i).val := by
  rw [first, get_entries]

/-- Check the indices as well as regressivity and idempotence. -/
def checkPattern (l : List (ℕ × ℕ)) : Bool :=
  (List.range l.length).all fun i => decide
    ((l.getD i (0, 0)).1 = i ∧ first l i ≤ i ∧ first l (first l i) = first l i)

open Primrec in
theorem primrec_checkPattern : Primrec checkPattern := by
  have hf : Primrec fun p : List (ℕ × ℕ) × ℕ => first p.1 p.2 :=
    primrec_first.comp fst snd
  have hi : Primrec fun p : List (ℕ × ℕ) × ℕ => (p.1.getD p.2 (0, 0)).1 :=
    fst.comp ((list_getD (0, 0)).comp fst snd)
  exact list_all (list_range.comp list_length)
    ((Primrec.eq.comp hi snd).and ((nat_le.comp hf snd).and
      (Primrec.eq.comp (primrec_first.comp fst hf) hf))).decide.to₂

theorem checkPattern_iff {l : List (ℕ × ℕ)} {n : ℕ} :
    l.length = n ∧ checkPattern l = true ↔ ∃ p : Pattern n, entries p = l := by
  simp only [checkPattern, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, h⟩
    let f : Fin l.length → Fin l.length := fun i =>
      ⟨first l i.val, (h i.val i.isLt).2.1.trans_lt i.isLt⟩
    let p : Pattern l.length :=
      ⟨f, fun i => ⟨(h i.val i.isLt).2.1, Fin.ext (h i.val i.isLt).2.2⟩⟩
    refine ⟨p, List.ext_get (by simp [entries]) ?_⟩
    intro i hi hj
    simp only [entries, List.get_ofFn]
    change (i, first l i) = l[i]
    have h₁ := (h i hj).1
    rw [List.getD_eq_getElem _ _ hj] at h₁
    exact Prod.ext h₁.symm (by rw [first, List.getD_eq_getElem _ _ hj])
  · rintro ⟨p, rfl⟩
    refine ⟨by simp [entries], ?_⟩
    intro i hi
    let j : Fin n := ⟨i, by simpa [entries] using hi⟩
    change ((entries p).getD j.val (0, 0)).1 = j.val ∧ first (entries p) j.val ≤ j.val ∧
      first (entries p) (first (entries p) j.val) = first (entries p) j.val
    rw [get_entries, first_entries, first_entries, p.first_first]
    exact ⟨rfl, p.first_le j, rfl⟩

/-- Reject wrong arities, nonexistent symbols and malformed equality patterns. -/
def Valid (r : Raw) : Prop :=
  symbolArity r.2.1 = some r.1 ∧ r.2.2.2.length = r.1 ∧ checkPattern r.2.2.2 = true

instance : DecidablePred Valid := fun r => by unfold Valid; infer_instance

open Primrec in
theorem primrec_valid : PrimrecPred Valid :=
  (Primrec.eq.comp (primrec_symbolArity.comp (fst.comp snd)) (option_some.comp fst)).and
    ((Primrec.eq.comp (list_length.comp (snd.comp (snd.comp snd))) fst).and (Primrec.eq.comp
        (primrec_checkPattern.comp (snd.comp (snd.comp snd))) (const true)))

theorem valid_iff {r : Raw} : Valid r ↔ ∃ a : Atom lang, raw a = r := by
  rcases r with ⟨n, s, b, l⟩
  dsimp only [Valid]
  rw [symbolArity_iff, checkPattern_iff]
  constructor
  · rintro ⟨⟨R, rfl⟩, p, rfl⟩
    exact ⟨⟨n, R, b, p⟩, rfl⟩
  · rintro ⟨a, ha⟩
    cases a
    simp only [raw, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨⟨_, rfl⟩, _, rfl⟩

/-- A total inverse on lengths, with no answer at unused lengths.
The canonical decoder also rejects numbers outside the range of encoding. -/
def readTest (k : ℕ) : Option Raw :=
  if 7 ≤ k then (decode₂ Raw (k - 7)).bind fun r => if Valid r then some r else none
  else none

open Primrec in
theorem primrec_readTest : Primrec readTest :=
  Primrec.ite (nat_le.comp (const 7) Primrec.id)
    ((option_bind₁ (Primrec.ite primrec_valid option_some (const none))).comp
      (Primrec.decode₂.comp (nat_sub.comp Primrec.id (const 7)))) (const none)

theorem readTest_size (a : Atom lang) : readTest a.size = some (raw a) := by
  have h : Valid (raw a) := valid_iff.mpr ⟨a, rfl⟩
  rw [readTest, size_eq, ite_eq_left (by omega), Nat.add_sub_cancel, ← encode_raw,
    decode₂_encode, Option.bind_some, ite_eq_left h]

theorem readTest_iff {k : ℕ} {r : Raw} :
    readTest k = some r ↔ ∃ a : Atom lang, a.size = k ∧ raw a = r := by
  refine ⟨?_, by rintro ⟨a, rfl, rfl⟩; exact readTest_size a⟩
  unfold readTest
  split
  · intro h
    obtain ⟨d, hd, he⟩ := Option.bind_eq_some_iff.mp h
    split at he
    · rename_i hv
      obtain ⟨a, rfl⟩ := valid_iff.mp hv
      have hi := decode₂_eq_some.mp hd
      rw [encode_raw] at hi
      exact ⟨a, by rw [size_eq]; omega, Option.some.inj he⟩
    · contradiction
  · simp

theorem isSome_readTest_iff (k : ℕ) :
    (readTest k).isSome = true ↔ ∃ a : Atom lang, a.size = k := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨_, h⟩ => let ⟨a, e, _⟩ := readTest_iff.mp h; ⟨a, e⟩,
    by rintro ⟨a, rfl⟩; exact ⟨_, readTest_size a⟩⟩

theorem primrec_testLengths : PrimrecPred fun k => ∃ a : Atom lang, a.size = k :=
  (Primrec.eq.comp (Primrec.option_isSome.comp primrec_readTest)
    (Primrec.const true)).of_eq isSome_readTest_iff

theorem computable_testLengths : ComputablePred fun k => ∃ a : Atom lang, a.size = k :=
  primrec_testLengths.computablePred

/-- The graph of the enumeration, on ordinary natural-number codes. -/
theorem primrec_testGraph : PrimrecPred fun p : ℕ × ℕ =>
    ∃ a : Atom lang, a.size = p.1 ∧ a.serial = p.2 := by
  refine (Primrec.eq.comp (Primrec.option_map₁ Primrec.encode |>.comp
    (primrec_readTest.comp Primrec.fst)) (Primrec.option_some.comp Primrec.snd)).of_eq ?_
  intro p
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨r, hr, he⟩
    obtain ⟨a, ha, rfl⟩ := readTest_iff.mp hr
    exact ⟨a, ha, (encode_raw a).symm.trans he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨raw a, ha ▸ readTest_size a, (encode_raw a).trans he⟩

end VCSimpler.FO.Auxiliary.EffectiveTests
