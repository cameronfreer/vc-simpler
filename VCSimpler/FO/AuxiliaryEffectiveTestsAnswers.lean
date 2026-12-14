module

public import VCSimpler.FO.AuxiliaryEffectiveTests
public import VCSimpler.FO.AuxiliaryEffectiveDiagramRead
public import VCSimpler.FO.TriangleAllowed

/-! # Reading the literal reported by a triangle test

For T3 we need the actual ordered arguments, with repeated positions
restored and all padding dropped. We use the same numeric relation keys
as the finite diagram enumeration, including the mark symbols when present.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveTests

open TestIndices Encodable
open EffectiveDiagram (key holds primrec_holds)

/-- The positions of the distinct arguments in order of first occurrence. -/
def fixed (l : List (ℕ × ℕ)) : List ℕ :=
  (List.range l.length).filter fun i => decide (first l i = i)

open Primrec in
theorem primrec_fixed : Primrec fixed := by
  have hr : PrimrecRel fun (i : ℕ) l => first l i = i :=
    (Primrec.eq.comp (primrec_first.comp snd fst) fst).primrecRel
  exact hr.listFilter.comp (list_range.comp list_length) Primrec.id

theorem fixed_entries {n : ℕ} (p : Pattern n) :
    fixed (entries p) = p.positions.sort.map Fin.val := by
  apply List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _)
    (List.pairwise_map.mpr (p.positions.sortedLT_sort.pairwise.imp
      (fun h => Fin.lt_def.mp h)))
  intro i
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map,
    Finset.mem_sort, Pattern.positions, Finset.mem_filter, Finset.mem_univ, true_and]
  have hl : (entries p).length = n := List.length_ofFn
  rw [hl]
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨⟨i, hi⟩, Fin.ext ((first_entries p ⟨i, hi⟩).symm.trans h), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.isLt, (first_entries p j).trans (congrArg Fin.val hj)⟩

theorem fixed_length {n : ℕ} (p : Pattern n) : (fixed (entries p)).length = p.arity := by
  rw [fixed_entries, List.length_map, Finset.length_sort]

/-- Each argument refers to its index among the fixed positions. -/
def slots (l : List (ℕ × ℕ)) : List ℕ := l.map fun u => (fixed l).idxOf u.2

open Primrec in
theorem primrec_slots : Primrec slots :=
  list_map Primrec.id (list_idxOf.comp (snd.comp snd) (primrec_fixed.comp fst)).to₂

theorem slots_entries {n : ℕ} (p : Pattern n) :
    slots (entries p) = List.ofFn (Fin.val ∘ p.slots) := by
  rw [slots, fixed_entries]
  unfold entries
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change (p.positions.sort.map Fin.val).idxOf (p.first i).val = (p.slots i).val
  have hd := (p.positions.sort_nodup (· ≤ ·)).map Fin.val_injective
  have h : (p.slots i).val < (p.positions.sort.map Fin.val).length := by
    rw [List.length_map, Finset.length_sort]
    exact (p.slots i).isLt
  have eq := hd.idxOf_getElem _ h
  rw [List.getElem_map] at eq
  rw [← p.position_slots i]
  exact eq

/-- Return the requested truth value and the atomic diagram key to check.
The input is the list of all centers of the test in cycle and path order. -/
def answer (c : List ℕ) : Option (Bool × EffectiveDiagram.Atom) :=
  (readTest c.length).map fun r =>
    (r.2.2.1, (r.1, encode r.2.1), (slots r.2.2.2).map fun j => c.getD j 0)

open Primrec in
theorem primrec_answer : Primrec answer :=
  option_map (primrec_readTest.comp list_length) (to₂
    ((fst.comp (snd.comp (snd.comp snd))).pair
      (((fst.comp snd).pair (Primrec.encode.comp (fst.comp (snd.comp snd)))).pair
        (list_map (primrec_slots.comp (snd.comp (snd.comp (snd.comp snd))))
          ((list_getD 0).comp (fst.comp fst) snd).to₂))))

variable {X : Type}

theorem answer_size (e : X ↪ ℕ) (a : Atom lang) (c : Fin a.size → X) :
    answer (List.ofFn (e ∘ c)) = some (a.sign, key e ⟨a.n, a.symbol⟩
      (a.pattern.expand (c ∘ Fin.castLE a.arity_le_size))) := by
  rw [answer, List.length_ofFn, readTest_size, Option.map_some]
  dsimp only [raw, key]
  rw [slots_entries, List.map_ofFn]
  refine congrArg some (Prod.ext rfl (Prod.ext rfl (congrArg List.ofFn ?_)))
  funext i
  have h : (a.pattern.slots i).val < (List.ofFn (e ∘ c)).length := by
    rw [List.length_ofFn]
    exact (a.pattern.slots i).isLt.trans_le a.arity_le_size
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ h, List.getElem_ofFn]
  rfl

theorem answer_iff {k : ℕ} (e : X ↪ ℕ) (c : Fin k → X)
    (b : Bool) (d : EffectiveDiagram.Atom) :
    answer (List.ofFn (e ∘ c)) = some (b, d) ↔
      ∃ (a : Atom lang) (h : a.size = k), a.sign = b ∧
        key e ⟨a.n, a.symbol⟩
          (a.pattern.expand (c ∘ Fin.castLE (a.arity_le_size.trans_eq h))) = d := by
  constructor
  · intro h
    have hs : (readTest k).isSome = true := by
      have he := congrArg Option.isSome h
      simpa only [answer, List.length_ofFn, Option.isSome_map, Option.isSome_some] using he
    obtain ⟨a, rfl⟩ := (isSome_readTest_iff _).mp hs
    rw [answer_size] at h
    exact ⟨a, rfl, Prod.mk.inj (Option.some.inj h)⟩
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact answer_size e a c

/-- At unused lengths no literal needs checking. -/
def accepts (T : EffectiveDiagram.Table) (c : List ℕ) : Bool :=
  ((answer c).map fun d => decide (holds T d.2 = d.1)).getD true

open Primrec in
theorem primrec_accepts : Primrec₂ accepts :=
  (option_getD.comp (option_map (primrec_answer.comp snd) (to₂
    (Primrec.eq.decide.comp (primrec_holds.comp (fst.comp fst) (snd.comp snd))
      (fst.comp snd)))) (const true)).to₂

/-- A diagram only needs to give correct truth values on the queried symbols. -/
theorem accepts_iff [lang.Structure X] (e : X ↪ ℕ) (T : EffectiveDiagram.Table)
    (k : ℕ) (c : Fin k → X)
    (truth : ∀ a : Atom lang, a.size = k → ∀ x : Fin a.n → X,
      holds T (key e ⟨a.n, a.symbol⟩ x) = true ↔
        FirstOrder.Language.Structure.RelMap a.symbol x) :
    accepts T (List.ofFn (e ∘ c)) = true ↔ TriangleGraph.reports lang X k c := by
  by_cases h : ∃ a : Atom lang, a.size = k
  · obtain ⟨a, rfl⟩ := h
    rw [TriangleGraph.reports_at, accepts, answer_size, Option.map_some, Option.getD_some,
      decide_eq_true_eq, ← truth a rfl]
    exact Bool.eq_iff_iff
  · have he : readTest k = none := by
      cases hd : readTest k with
      | none => rfl
      | some r =>
        obtain ⟨a, ha, _⟩ := readTest_iff.mp hd
        exact (h ⟨a, ha⟩).elim
    exact iff_of_true (by simp [accepts, answer, he]) fun a ha => (h ⟨a, ha⟩).elim

theorem accepts_read {h n : ℕ} (e : X ↪ ℕ) {T : EffectiveDiagram.Table}
    (ht : T ∈ EffectiveDiagram.tables h n) (k : ℕ) (c : Fin k → X) :
    letI := (EffectiveDiagram.read e h T).model
    accepts T (List.ofFn (e ∘ c)) = true ↔ TriangleGraph.reports lang X k c := by
  let := (EffectiveDiagram.read e h T).model
  exact accepts_iff e T k c fun a _ x => (EffectiveDiagram.read_rel e ht a.symbol x).symm

/-- Direct comparison with the graph-side T3 formula. No model axioms are
needed. The table need only evaluate the positive literal used by this size. -/
theorem accepts_answers (G : SimpleGraph X) (e : X ↪ ℕ) (T : EffectiveDiagram.Table)
    (k : ℕ) (c : Fin k → X)
    (truth : ∀ a : Atom lang, a.size = k → ∀ x : Fin a.n → X,
      letI := HubFormulas.model G
      holds T (key e ⟨a.n, a.symbol⟩ x) = true ↔
        (TriangleGraph.T2.literal a.symbol true).Realize x) :
    accepts T (List.ofFn (e ∘ c)) = true ↔ TriangleGraph.Scheme.answers lang G k c := by
  let := HubFormulas.model G
  let aux : lang.Structure X :=
    { funMap := fun f => nomatch f
      RelMap := fun R x => (TriangleGraph.T2.literal R true).Realize x }
  exact (accepts_iff e T k c truth).trans
    (TriangleGraph.Scheme.on_tuple (L := lang) (G := G) (u := id)
      (fun _ _ => Iff.rfl) k c).symm

/-- The literal on formal positions, before substituting the center list. -/
def literalAt (k : ℕ) : Option (Bool × EffectiveDiagram.Atom) :=
  (readTest k).map fun r => (r.2.2.1, (r.1, encode r.2.1), slots r.2.2.2)

open Primrec in
theorem primrec_literalAt : Primrec literalAt :=
  (option_map₁ ((fst.comp (snd.comp snd)).pair
    ((fst.pair (Primrec.encode.comp (fst.comp snd))).pair
      (primrec_slots.comp (snd.comp (snd.comp snd)))))).comp primrec_readTest

theorem nat_primrec_literalAt : Nat.Primrec fun k => encode (literalAt k) :=
  Primrec.nat_iff.mp (Primrec.encode.comp primrec_literalAt)

theorem literalAt_iff {k : ℕ} {b : Bool} {d : EffectiveDiagram.Atom} :
    literalAt k = some (b, d) ↔ ∃ a : Atom lang, a.size = k ∧ a.sign = b ∧
      (EffectiveDiagram.symbolCode ⟨a.n, a.symbol⟩, List.ofFn (Fin.val ∘ a.slots)) = d := by
  rw [literalAt, Option.map_eq_some_iff]
  constructor
  · rintro ⟨r, hr, he⟩
    obtain ⟨a, ha, rfl⟩ := readTest_iff.mp hr
    dsimp only [raw] at he
    rw [slots_entries] at he
    exact ⟨a, ha, Prod.mk.inj he⟩
  · rintro ⟨a, rfl, rfl, rfl⟩
    refine ⟨_, readTest_size a, ?_⟩
    dsimp only [raw]
    rw [slots_entries]
    rfl

/-- The two numerical inputs are a length and a code for the signed
atomic formula on its initial positions. -/
theorem primrec_literalGraph : PrimrecPred fun p : ℕ × ℕ =>
    ∃ a : Atom lang, a.size = p.1 ∧
      encode (a.sign, EffectiveDiagram.symbolCode ⟨a.n, a.symbol⟩,
        List.ofFn (Fin.val ∘ a.slots)) = p.2 := by
  refine (Primrec.eq.comp (Primrec.option_map₁ Primrec.encode |>.comp
    (primrec_literalAt.comp Primrec.fst)) (Primrec.option_some.comp Primrec.snd)).of_eq ?_
  intro p
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨b, d⟩, hl, he⟩
    obtain ⟨a, ha, rfl, rfl⟩ := literalAt_iff.mp hl
    exact ⟨a, ha, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨_, literalAt_iff.mpr ⟨a, ha, rfl, rfl⟩, he⟩

end VCSimpler.FO.Auxiliary.EffectiveTests
