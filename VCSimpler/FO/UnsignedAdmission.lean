module

public import VCSimpler.FO.UnsignedCode
public import Mathlib.Data.Finset.Sort

/-! # The unsigned block laws and finite admissibility

Rows are tested by their threshold sets. Subblocks are presented on finite
ordinals, with all identifications of the root allowed in a copy request.
-/

@[expose] public section

namespace VCSimpler.FO.UnsignedCode

open Finset

variable {a d m n : ℕ}

namespace Data

variable {X : Type} [DecidableEq X] (p : Data X)

/-- The t-th threshold of the row on B, including the full mask at zero. -/
def cuts (B : Finset X) (t : ℕ) : Finset X := B.filter fun x => t ≤ p.row B x

theorem grade_zero_iff (B : Finset X) : p.grade B = 0 ↔ B = ∅ := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ p.empty⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (p.positive hx).not_ge ((p.le hx).trans h.le)

theorem cuts_low (B : Finset X) {t : ℕ} (ht : t ≤ 1) : p.cuts B t = B :=
  filter_true_of_mem fun _ hx => ht.trans (p.positive hx)

theorem cuts_nested (B : Finset X) (t : ℕ) : p.cuts B (t+1) ⊆ p.cuts B t := by
  intro x hx
  obtain ⟨hx, le⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, Nat.le_of_succ_le le⟩

end Data

/-- The structural requirements and clauses (i) and (ii) of the unsigned
block definition. The pointwise numerical bounds are fields of Data. -/
structure Laws {X : Type} [DecidableEq X] [Fintype X] (p : Data X) : Prop where
  empty : p.part ∅
  whole : p.part univ
  single : ∀ x, p.part {x}
  inter : Unsigned.InterClosed p.part
  mono : ∀ B A, p.part A → p.grade (B ∩ A) ≤ p.grade B
  legal : ∀ B A, p.part A → Unsigned.Legal p.part p.grade p.cuts (B ∩ A)
    (fun t => p.cuts B t ∩ A)
  agree : ∀ B A, p.part A → p.grade (B ∩ A) = p.grade B →
    ∀ x ∈ B ∩ A, p.row B x = p.row (B ∩ A) x
  lifts : ∀ B A, p.part A → Unsigned.Lifts p.part p.grade B A

theorem Laws.whole_legal {p : Data (Fin n)} (h : Laws p) (B : Finset (Fin n)) :
    Unsigned.Legal p.part p.grade p.cuts B (p.cuts B) := by
  simpa only [inter_univ] using h.legal B univ h.whole

/-- An isomorphism onto a closed subset. No laws are assumed of either
table, so quantifying over embeddings tests even the induced data itself. -/
structure Embedding (p : Data (Fin m)) (q : Data (Fin n)) where
  toEmbedding : Fin m ↪ Fin n
  image_part : q.part (univ.map toEmbedding)
  part : ∀ B, p.part B ↔ q.part (B.map toEmbedding)
  grade : ∀ B, q.grade (B.map toEmbedding) = p.grade B
  row : ∀ B x, q.row (B.map toEmbedding) (toEmbedding x) = p.row B x

namespace Embedding

variable {p : Data (Fin m)} {q : Data (Fin n)} {r : Data (Fin d)}

instance : CoeFun (Embedding p q) (fun _ => Fin m → Fin n) :=
  ⟨fun e => e.toEmbedding⟩

def range (e : Embedding p q) := univ.map e.toEmbedding

@[simp] theorem card_range (e : Embedding p q) : e.range.card = m := by
  simp [range]

theorem le (e : Embedding p q) : m ≤ n := by
  simpa using card_le_univ e.range

def refl (p : Data (Fin n)) (h : p.part univ) : Embedding p p where
  toEmbedding := Function.Embedding.refl _
  image_part := by simpa using h
  part := by simp
  grade := by simp
  row := by simp

def trans (e : Embedding p q) (f : Embedding q r) : Embedding p r where
  toEmbedding := e.toEmbedding.trans f.toEmbedding
  image_part := by rw [← map_map]; exact (f.part _).mp e.image_part
  part B := by rw [← map_map, ← f.part, ← e.part]
  grade B := by rw [← map_map, f.grade, e.grade]
  row B x := by
    rw [← map_map]
    exact (f.row _ _).trans (e.row _ _)

end Embedding

/-- Restrict all subsets and rows along a specified enumeration. -/
def Data.pullback (p : Data (Fin n)) (f : Fin m ↪ Fin n) : Data (Fin m) where
  part B := p.part (B.map f)
  grade B := p.grade (B.map f)
  row B x := p.row (B.map f) (f x)
  empty := by simp [p.empty]
  bound B := by simpa using p.bound (B.map f)
  positive hx := p.positive ((mem_map' f).mpr hx)
  le hx := p.le ((mem_map' f).mpr hx)
  outside hx := p.outside ((mem_map' f).not.mpr hx)

variable {p : Data (Fin n)} {E : Finset (Fin n)}

/-- Any enumeration of a closed subset gives an embedding. -/
def Embedding.pullback (p : Data (Fin n)) (f : Fin m ↪ Fin n) (closed : p.part (univ.map f)) :
    Embedding (p.pullback f) p where
  toEmbedding := f
  image_part := closed
  part _ := Iff.rfl
  grade _ := rfl
  row _ _ := rfl

/-- Conversely the embedding determines its source table, including all
closed subsets and the zero entries off each mask. -/
theorem Embedding.eq_pullback {q : Data (Fin m)} (e : Embedding q p) :
    q = p.pullback e.toEmbedding := by
  have part : q.part = (p.pullback e.toEmbedding).part := funext fun B => propext (e.part B)
  have grade : q.grade = (p.pullback e.toEmbedding).grade := funext fun B => (e.grade B).symm
  have row : q.row = (p.pullback e.toEmbedding).row :=
    funext fun B => funext fun x => (e.row B x).symm
  generalize p.pullback e.toEmbedding = r at part grade row ⊢
  cases q
  cases r
  dsimp only at part grade row
  cases part
  cases grade
  cases row
  rfl

/-- Every actual part has a finite-ordinal presentation, independently of
whether the ambient table is admissible. -/
def Data.onPart (p : Data (Fin n)) (E : Finset (Fin n)) : Data (Fin E.card) :=
  p.pullback (E.orderEmbOfFin rfl).toEmbedding

def Embedding.ofPart (h : p.part E) : Embedding (p.onPart E) p :=
  Embedding.pullback p (E.orderEmbOfFin rfl).toEmbedding (by rw [map_orderEmbOfFin_univ]; exact h)

@[simp] theorem Embedding.range_ofPart (h : p.part E) : (Embedding.ofPart h).range = E :=
  map_orderEmbOfFin_univ E rfl

/-- All proper subblocks must be admissible in every enumeration. For a
request over A inside E, the copy of D lands in the ambient block and is
only required to agree on A. Both recursive calls strictly decrease size. -/
def Admissible {n : ℕ} (p : Data (Fin n)) : Prop :=
  Laws p ∧
  (∀ m, m < n → ∀ q : Data (Fin m), Embedding q p → Admissible q) ∧
  ∀ E : Finset (Fin n), p.part E → E.card < n →
    ∀ a, a ≤ E.card → ∀ A : Data (Fin a), ∀ i : Embedding A p, i.range ⊆ E →
    ∀ d, d < E.card → ∀ D : Data (Fin d), Admissible D →
    ∀ j : Embedding A D, D.grade univ = A.grade univ →
      ∃ f : Embedding D p, ∀ x, f (j x) = i x
termination_by n
decreasing_by all_goals omega

theorem admissible_iff :
    Admissible p ↔ Laws p ∧
    (∀ m, m < n → ∀ q : Data (Fin m), Embedding q p → Admissible q) ∧
    ∀ E : Finset (Fin n), p.part E → E.card < n →
      ∀ a, a ≤ E.card → ∀ A : Data (Fin a), ∀ i : Embedding A p, i.range ⊆ E →
      ∀ d, d < E.card → ∀ D : Data (Fin d), Admissible D →
      ∀ j : Embedding A D, D.grade univ = A.grade univ →
        ∃ f : Embedding D p, ∀ x, f (j x) = i x := by
  rw [Admissible]

namespace Admissible

theorem laws (h : Admissible p) : Laws p := (admissible_iff.mp h).1

theorem subblock (h : Admissible p) {q : Data (Fin m)} (e : Embedding q p) (lt : m < n) :
    Admissible q := (admissible_iff.mp h).2.1 m lt q e

theorem pullback (h : Admissible p) (f : Fin m ↪ Fin n) (closed : p.part (univ.map f))
    (lt : m < n) : Admissible (p.pullback f) :=
  h.subblock (Embedding.pullback p f closed) lt

theorem onPart (h : Admissible p) (part : p.part E) (lt : E.card < n) :
    Admissible (p.onPart E) := h.subblock (Embedding.ofPart part) lt

theorem copy (h : Admissible p) (part : p.part E) (lt : E.card < n)
    {A : Data (Fin a)} (i : Embedding A p) (sub : i.range ⊆ E)
    {D : Data (Fin d)} (small : d < E.card) (hd : Admissible D)
    (j : Embedding A D) (same : D.grade univ = A.grade univ) :
    ∃ f : Embedding D p, ∀ x, f (j x) = i x :=
  (admissible_iff.mp h).2.2 E part lt a (by simpa using card_le_card sub) A i sub
    d small D hd j same

end Admissible

/-- A formulation with an actual root subset, using its canonical presentation. -/
theorem Admissible.copy_onPart (h : Admissible p) (part : p.part E) (lt : E.card < n)
    {A : Finset (Fin n)} (root : p.part A) (sub : A ⊆ E)
    {D : Data (Fin d)} (small : d < E.card) (hd : Admissible D)
    (j : Embedding (p.onPart A) D) (same : D.grade univ = p.grade A) :
    ∃ f : Embedding D p, ∀ x, f (j x) = Embedding.ofPart root x := by
  have grade := (Embedding.ofPart root).grade univ
  change p.grade (Embedding.ofPart root).range = _ at grade
  rw [Embedding.range_ofPart] at grade
  exact h.copy part lt (Embedding.ofPart root) (by simpa using sub) small hd j (same.trans grade)

section Small

private theorem small_card (hn : n ≤ 1) (B : Finset (Fin n)) : B.card ≤ 1 :=
  (card_le_univ B).trans (by simpa using hn)

private theorem small_subset (hn : n ≤ 1) {W B : Finset (Fin n)} (sub : W ⊆ B) :
    W = ∅ ∨ W = B := by
  rcases eq_empty_or_nonempty W with h | h
  · exact Or.inl h
  · exact Or.inr (eq_of_subset_of_card_le sub ((small_card hn B).trans (card_pos.mpr h)))

private theorem small_change (p : Data (Fin n)) (hn : n ≤ 1)
    {W B : Finset (Fin n)} (sub : W ⊆ B) : Unsigned.Change p.part p.grade B W := by
  rcases small_subset hn sub with rfl | rfl
  · exact Unsigned.Change.empty p.grade_zero_iff _
  · exact Unsigned.Change.refl _

/-- At size at most one every subset is empty or the whole. The numerical
bounds in Data already force every legal row and grade. -/
theorem laws_of_le_one (hn : n ≤ 1) (empty : p.part ∅) (whole : p.part univ) : Laws p := by
  have parts (B : Finset (Fin n)) : p.part B := by
    rcases small_subset hn (subset_univ B) with rfl | rfl <;> assumption
  refine ⟨empty, whole, fun _ => parts _, fun _ _ _ _ => parts _, ?_, ?_, ?_, ?_⟩
  · intro B A _
    rcases small_subset hn (inter_subset_left (s₁ := B) (s₂ := A)) with e | e
    · rw [e, p.empty]; exact Nat.zero_le _
    · rw [e]
  · intro B A _
    have low (t : ℕ) (ht : t ≤ 1) : p.cuts B t ∩ A = B ∩ A := by rw [p.cuts_low B ht]
    have nested (t : ℕ) : p.cuts B (t+1) ∩ A ⊆ p.cuts B t ∩ A :=
      inter_subset_inter_right (p.cuts_nested B t)
    have bound := (p.bound (B ∩ A)).trans (small_card hn _)
    refine ⟨low, nested, Or.inr (fun t ht => low t (ht.trans bound)), ?_,
      fun t _ => small_change p hn (nested t)⟩
    rw [low _ bound]
    exact Unsigned.Change.refl _
  · intro B A _ _ x hx
    rcases small_subset hn (show B ∩ A ⊆ B from inter_subset_left) with e | e
    · simp [e] at hx
    · rw [e]
  · intro B A _ R change
    rcases small_subset hn (show B ∩ A ⊆ B from inter_subset_left) with e | e
    · have r : R = ∅ := subset_empty.mp (e ▸ change.1)
      subst R
      exact ⟨∅, Unsigned.Change.empty p.grade_zero_iff _, empty_inter _, rfl⟩
    · exact ⟨R, by rwa [e] at change, inter_eq_left.mpr (change.1.trans inter_subset_right), rfl⟩

theorem admissible_empty_iff (q : Data (Fin 0)) : Admissible q ↔ q.part ∅ := by
  refine ⟨fun h => h.laws.empty, fun empty => admissible_iff.mpr ?_⟩
  refine ⟨laws_of_le_one (by decide) empty (by simpa using empty), ?_, ?_⟩
  · intro m lt; omega
  · intro E _ lt; omega

theorem admissible_singleton_iff (q : Data (Fin 1)) :
    Admissible q ↔ q.part ∅ ∧ q.part univ := by
  refine ⟨fun h => ⟨h.laws.empty, h.laws.whole⟩, fun h => admissible_iff.mpr ?_⟩
  refine ⟨laws_of_le_one le_rfl h.1 h.2, ?_, ?_⟩
  · intro m lt D e
    have : m = 0 := by omega
    subst m
    apply (admissible_empty_iff D).mpr
    exact (e.part ∅).mpr (by simpa using h.1)
  · intro E _ lt a _ A i _ d small
    omega

/-- Concrete tables for the two base cases. -/
def baseData (n : ℕ) : Data (Fin n) where
  part _ := True
  grade B := B.card
  row B x := if x ∈ B then 1 else 0
  empty := card_empty
  bound _ := le_rfl
  positive hx := by simp [hx]
  le hx := by rw [ite_eq_left hx]; exact card_pos.mpr ⟨_, hx⟩
  outside hx := ite_eq_right hx

theorem admissible_empty : Admissible (baseData 0) :=
  (admissible_empty_iff _).mpr trivial

theorem admissible_singleton : Admissible (baseData 1) :=
  (admissible_singleton_iff _).mpr ⟨trivial, trivial⟩

end Small

end VCSimpler.FO.UnsignedCode
