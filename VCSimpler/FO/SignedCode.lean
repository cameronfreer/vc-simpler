module

public import VCSimpler.FO.Signed
public import VCSimpler.FO.Language

/-! # The one-list signed row test and the relational language on owners -/

@[expose] public section

namespace VCSimpler.FO.SignedCode

open Finset Signed TableCode FirstOrder

/-- Both signed table symbols use the edge size of the power representation. -/
abbrev width := Supports.Rule.width .power

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

section Rows

variable {X I : Type} [DecidableEq X] [Fintype X] {n : ℕ} [NeZero n]
  (p : Signed.Block X) (t : ℕ → I)

/-- The entry at the first listed point, ignoring multiplicities in the mask. -/
def output (B : Finset X) (x : X) : I × I :=
  if x ∈ p.pos B then (t (p.mag B x), t 0) else (t 0, t (p.mag B x))

def R (a : Fin n → X) (u v : I) : Prop :=
  (u, v) = output p t (mask a) (a 0)

theorem unique_output (a : Fin n → X) : ∃! z : I × I, R p t a z.1 z.2 :=
  ⟨output p t (mask a) (a 0), rfl, fun _ h => h⟩

theorem singleton (x : X) : p.pos {x} = {x} ∧ p.mag {x} x = 1 := by
  obtain ⟨y, hy⟩ := p.live (singleton_nonempty x)
  have eq : y = x := mem_singleton.mp (p.sub _ hy)
  subst y
  exact ⟨Finset.Subset.antisymm (p.sub _) (singleton_subset_iff.mpr hy),
    Nat.le_antisymm (by simpa using p.bounded (mem_singleton_self x))
      (p.positive (mem_singleton_self x))⟩

theorem diagonal (x : X) (u v : I) :
    R p t (fun _ : Fin n => x) u v ↔ u = t 1 ∧ v = t 0 := by
  have hm : mask (fun _ : Fin n => x) = {x} := by ext; simp [mask, eq_comm]
  simp [R, hm, output, (singleton p x).1, (singleton p x).2]

/-- Query a row by padding the list while keeping the queried point first. -/
def Reads (n : ℕ) [NeZero n] (B : Finset X) (x : X) (u v : I) : Prop :=
  ∃ a : Fin n → X, mask a = B ∧ a 0 = x ∧ R p t a u v

variable {B W : Finset X} {x : X}

theorem reads_iff (size : B.card ≤ n) (u v : I) :
    Reads p t n B x u v ↔ x ∈ B ∧ (u, v) = output p t B x := by
  constructor
  · rintro ⟨a, rfl, rfl, h⟩
    exact ⟨mem_image_of_mem a (mem_univ 0), h⟩
  · rintro ⟨hx, h⟩
    obtain ⟨a, ha, h₀⟩ := exists_list size hx
    exact ⟨a, ha, h₀, by rwa [R, ha, h₀]⟩

theorem positive_iff (ht : Function.Injective t) (size : B.card ≤ n) (j : ℕ) :
    Reads p t n B x (t j) (t 0) ↔ x ∈ p.pos B ∧ p.mag B x = j := by
  rw [reads_iff p t size, output]
  by_cases h : x ∈ p.pos B
  · simp [h, p.sub B h, ht.eq_iff, eq_comm]
  · simp only [h, ite_false, Prod.mk.injEq, ht.eq_iff, false_and, iff_false]
    rintro ⟨hx, _, e⟩
    exact (p.positive hx).ne e

theorem negative_iff (ht : Function.Injective t) (size : B.card ≤ n) (j : ℕ) :
    Reads p t n B x (t 0) (t j) ↔ x ∈ B ∧ x ∉ p.pos B ∧ p.mag B x = j := by
  rw [reads_iff p t size, output]
  by_cases h : x ∈ p.pos B
  · simp only [h, ite_true, Prod.mk.injEq, ht.eq_iff, not_true_eq_false, false_and,
      and_false, iff_false]
    rintro ⟨hx, e, _⟩
    exact (p.positive hx).ne e
  · simp [h, ht.eq_iff, eq_comm]

theorem mag_iff (ht : Function.Injective t) (size : B.card ≤ n) (j : ℕ) :
    p.mag B x = j ↔ (x ∉ B ∧ j = 0) ∨
      Reads p t n B x (t j) (t 0) ∨ Reads p t n B x (t 0) (t j) := by
  rw [positive_iff p t ht size, negative_iff p t ht size]
  by_cases hx : x ∈ B
  · by_cases h : x ∈ p.pos B <;> simp [h, hx]
  · have h : x ∉ p.pos B := fun a => hx (p.sub B a)
    simp [hx, h, p.outside hx, eq_comm]

theorem pos_iff (ht : Function.Injective t) (size : B.card ≤ n) :
    x ∈ p.pos B ↔ ∃ j ≤ n, Reads p t n B x (t j) (t 0) := by
  simp_rw [positive_iff p t ht size]
  exact ⟨fun hx => ⟨_, (p.bounded (p.sub B hx)).trans size, hx, rfl⟩,
    fun ⟨_, _, hx, _⟩ => hx⟩

/-- Parts come from the support diagram. The test supplies all remaining
information needed for the change relation, including on empty traces. -/
theorem change_iff (ht : Function.Injective t) (size : B.card ≤ n) :
    p.Change B W ↔ W ⊆ B ∧ ∀ A, p.part A →
      (∀ x, ∀ j ≤ n, Reads p t n (B ∩ A) x (t j) (t 0) → x ∈ W) → B ∩ A ⊆ W := by
  have bound (A : Finset X) : (B ∩ A).card ≤ n :=
    (card_le_card inter_subset_left).trans size
  constructor
  · rintro ⟨sub, keep⟩
    refine ⟨sub, fun A a h => keep A a ?_⟩
    intro x hx
    obtain ⟨j, hj, r⟩ := (pos_iff p t ht (bound A)).mp hx
    exact h x j hj r
  · rintro ⟨sub, keep⟩
    exact ⟨sub, fun A a h => keep A a fun _ j hj r =>
      h ((pos_iff p t ht (bound A)).mpr ⟨j, hj, r⟩)⟩

/-- Once the supports have identified the parts, the induced table diagram
uniquely determines the signed block. -/
theorem determined {q : Signed.Block X} (ht : Function.Injective t)
    (size : Fintype.card X ≤ n) (parts : ∀ A, p.part A ↔ q.part A)
    (same : ∀ (a : Fin n → X) u v, R p t a u v ↔ R q t a u v) : p = q := by
  have bound (A : Finset X) := (card_le_univ A).trans size
  have read (A : Finset X) (x : X) (u v : I) :
      Reads p t n A x u v ↔ Reads q t n A x u v := by
    simp only [Reads, same]
  have signs : p.pos = q.pos := by
    funext A
    ext x
    simp only [pos_iff p t ht (bound A), pos_iff q t ht (bound A), read]
  have rows : p.mag = q.mag := by
    funext A x
    rw [mag_iff p t ht (bound A), read, read, ← mag_iff q t ht (bound A)]
  have closed : p.part = q.part := funext fun A => propext (parts A)
  cases p with
  | mk ps _ _ _ pm =>
    cases q with
    | mk qs _ _ _ qm =>
      cases ps
      cases qs
      dsimp only at signs rows closed
      cases signs
      cases rows
      cases closed
      rfl

end Rows

/-! ## The relational signature

Height zero contains the order sort, its strict order and the singleton
test for t₀. Each positive level adds one constant test and two signed table tests.
Parent and transport are present exactly at levels with a predecessor ≥ 1.
-/

inductive Base
  | order | lt | initial
  deriving Fintype, DecidableEq

inductive Level
  | constant | nodes | vertices | marked | similarity | weight | table (positive : Bool)
  deriving Fintype, DecidableEq

inductive Transition
  | parent | transport
  deriving Fintype, DecidableEq

def stock : ℕ → Type
  | 0 => Base
  | 1 => Level
  | _+2 => Level ⊕ Transition

instance (n : ℕ) : Fintype (stock n) := by
  match n with
  | 0 => exact inferInstanceAs (Fintype Base)
  | 1 => exact inferInstanceAs (Fintype Level)
  | _+2 => exact inferInstanceAs (Fintype (Level ⊕ Transition))

def levelArity (n : ℕ) : Level → ℕ
  | .similarity | .weight => 3
  | .table _ => n * width n + 1
  | _ => 1

def arity : (n : ℕ) → stock n → ℕ
  | 0, .lt => 2
  | 0, _ => 1
  | 1, s => levelArity 1 s
  | n+2, .inl s => levelArity (n+2) s
  | _+2, .inr .parent => 2
  | n+2, .inr .transport => 1 + width (n+1) + width (n+2)

abbrev Symbol := Σ n, stock n

def language : Language where
  Functions _ := Empty
  Relations k := {s : Symbol // arity s.1 s.2 = k}

instance : language.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
instance (k : ℕ) : Countable (language.Relations k) :=
  inferInstanceAs (Countable {s : Symbol // arity s.1 s.2 = k})

theorem countable_language : Countable (Σ k, language.Relations k) := inferInstance

theorem finite_truncation (h : ℕ) : Finite (Σ n : Fin (h+1), stock n.val) := by
  infer_instance

def tableSymbol (n : ℕ) [NeZero n] (positive : Bool) : language.Relations (n * width n + 1) := by
  have hn := NeZero.ne n
  match n with
  | 0 => exact False.elim (hn rfl)
  | 1 => exact ⟨⟨1, Level.table positive⟩, rfl⟩
  | k+2 => exact ⟨⟨k+2, Sum.inl (Level.table positive)⟩, rfl⟩

def transportSymbol (k : ℕ) :
    language.Relations (1 + width (k+1) + width (k+2)) :=
  ⟨⟨k+2, Sum.inr Transition.transport⟩, rfl⟩

/-! ## Pairs of order values as an internal code

Here D is the owner sort. Each row of the input array lists the vertices
of one edge. A sign places the magnitude in one of two slots, with zero in the other.
Only a single order variable occurs in either relation below. -/

section Tuples

variable {X D : Type} [DecidableEq X] [Fintype X] [DecidableEq D]
  {n : ℕ} [NeZero n] (p : Signed.Block X) (s : X → Finset D) (t : ℕ → D)

def pack (a : Fin n → Fin (width n) → D) (u v : D) : Fin (n * width n + 2) → D :=
  Fin.append (fun i => Function.uncurry a (finProdFinEquiv.symm i))
    (fun j : Fin 2 => if j = 0 then u else v)

def vertices (z : Fin (n * width n + 2) → D) (i : Fin n) : Finset D :=
  univ.image fun j : Fin (width n) => z (Fin.castAdd 2 (finProdFinEquiv (i, j)))

/-- The local relation on raw tuples. With supports of the prescribed width,
a repeated vertex within one edge cannot realize the support. -/
def tupleR (z : Fin (n * width n + 2) → D) : Prop :=
  ∃ a : Fin n → X, (∀ i, vertices z i = s (a i)) ∧
    R p t a (z (Fin.natAdd (n * width n) (0 : Fin 2)))
      (z (Fin.natAdd (n * width n) (1 : Fin 2)))

omit [NeZero n] in
theorem vertices_pack (a : Fin n → Fin (width n) → D) (u v : D) (i : Fin n) :
    vertices (pack a u v) i = univ.image (a i) := by
  simp only [vertices, pack, Fin.append_left, Equiv.symm_apply_apply, Function.uncurry]

theorem tupleR_pack (a : Fin n → Fin (width n) → D) (u v : D) :
    tupleR p s t (pack a u v) ↔
      ∃ b : Fin n → X, (∀ i, univ.image (a i) = s (b i)) ∧ R p t b u v := by
  simp only [tupleR, vertices_pack]
  simp [pack, Fin.append_right]

/-- Reordering vertices independently on each listed edge leaves the test
unchanged. In particular it reads the signed row of the given list. -/
theorem tupleR_iff (inj : Function.Injective s) {b : Fin n → X}
    {a : Fin n → Fin (width n) → D} (ha : ∀ i, univ.image (a i) = s (b i)) (u v : D) :
    tupleR p s t (pack a u v) ↔ R p t b u v := by
  rw [tupleR_pack]
  constructor
  · rintro ⟨c, hc, h⟩
    have eq : c = b := funext fun i => inj ((hc i).symm.trans (ha i))
    rwa [← eq]
  · exact fun h => ⟨b, ha, h⟩

/-- The diagonal is the edge test, including its failure on nonedges. -/
theorem edge_iff (a : Fin (width n) → D) :
    tupleR p s t (pack (fun _ : Fin n => a) (t 1) (t 0)) ↔
      ∃ x, univ.image a = s x := by
  rw [tupleR_pack]
  constructor
  · rintro ⟨b, hb, _⟩
    exact ⟨b 0, hb 0⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ => x, fun _ => hx, (diagonal p t x _ _).mpr ⟨rfl, rfl⟩⟩

variable {P Q : Finset (Finset X)} {U W : Finset D}

theorem distinct_vertices (h : Supports.Block n s univ P W .power)
    {a : Fin n → Fin (width n) → D} {u v : D}
    (r : tupleR p s t (pack a u v)) (i : Fin n) : Function.Injective (a i) := by
  obtain ⟨b, hb, _⟩ := (tupleR_pack p s t a u v).mp r
  have eq : (univ.image (a i)).card = (univ : Finset (Fin (width n))).card := by
    rw [hb i, h.card_support (mem_univ _), card_univ, Fintype.card_fin]
  exact fun _ _ e => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) e

omit [NeZero n] in
theorem list_support (h : Supports.Block n s univ P W .power) (x : X) :
    ∃ a : Fin (width n) → D, univ.image a = s x := by
  let e : ↥(s x) ≃ Fin (width n) := (s x).equivFinOfCardEq (h.card_support (mem_univ x))
  refine ⟨fun j => (e.symm j).val, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact (e.symm j).property
  · intro hy
    exact mem_image.mpr ⟨e ⟨y, hy⟩, mem_univ _, by simp⟩

omit [NeZero n] in
theorem part_iff_closure (h : Supports.Block n s univ P W .power) (A : Finset X) :
    A ∈ P ↔ Supports.closure s univ A = A := by
  have least := h.least (subset_univ A)
  exact ⟨fun ha => Finset.Subset.antisymm (least.2 ⟨ha, Subset.refl _⟩) least.1.2,
    fun eq => eq ▸ least.1.1⟩

/-- After identifying edges by their supports, equality of the raw table
relations determines the signed block, even with different padding places. -/
theorem determined_of_tupleR {q : Signed.Block X} (ht : Function.Injective t)
    (h : Supports.Block n s univ P W .power) (g : Supports.Block n s univ Q U .power)
    (hp : ∀ A, p.part A ↔ A ∈ P) (hq : ∀ A, q.part A ↔ A ∈ Q)
    (same : ∀ z, tupleR (n := n) p s t z ↔ tupleR (n := n) q s t z) : p = q := by
  have inj : Function.Injective s :=
    fun _ _ e => h.support_injective (mem_univ _) (mem_univ _) e.le
  apply determined p t ht (n := n) (by simpa using h.bound)
  · intro A
    rw [hp, hq, part_iff_closure s h, part_iff_closure s g]
  · intro b u v
    choose a ha using fun i => list_support s h (b i)
    exact (tupleR_iff p s t inj ha u v).symm.trans
      ((same (pack a u v)).trans (tupleR_iff q s t inj ha u v))

open FirstOrder.Language.Structure

variable [language.Structure D]

/-- The actual relations use one order argument. -/
def signedArgs (a : Fin n → Fin (width n) → D) (u : D) : Fin (n * width n + 1) → D :=
  Fin.append (fun i => Function.uncurry a (finProdFinEquiv.symm i)) (fun _ : Fin 1 => u)

def report (a : Fin n → Fin (width n) → D) (u v : D) : Prop :=
  (v = t 0 ∧ RelMap (tableSymbol n true) (signedArgs a u)) ∨
  (u = t 0 ∧ RelMap (tableSymbol n false) (signedArgs a v))

/-- The local diagram condition in an ambient first-order structure. Only
lists from this block are constrained, so other light blocks can coexist. -/
def Displays (n : ℕ) [NeZero n] : Prop :=
  ∀ (b : Fin n → X) (a : Fin n → Fin (width n) → D),
    (∀ i, univ.image (a i) = s (b i)) → ∀ u v,
      report t a u v ↔ R p t b u v

variable {p s t}

/-- Padded queries can be made directly against the interpretation of Rₙ. -/
theorem Displays.reads_iff (display : Displays p s t n)
    (h : Supports.Block n s univ P W .power) (B : Finset X) (x : X) (u v : D) :
    Reads p t n B x u v ↔
      ∃ (b : Fin n → X) (a : Fin n → Fin (width n) → D),
        mask b = B ∧ b 0 = x ∧ (∀ i, univ.image (a i) = s (b i)) ∧
        report t a u v := by
  constructor
  · rintro ⟨b, hb, hx, r⟩
    choose a ha using fun i => list_support s h (b i)
    exact ⟨b, a, hb, hx, ha, (display b a ha u v).mpr r⟩
  · rintro ⟨b, a, hb, hx, ha, r⟩
    exact ⟨b, hb, hx, (display b a ha u v).mp r⟩

theorem Displays.positive (display : Displays p s t n)
    (ht : Function.Injective t) (b : Fin n → X) (a : Fin n → Fin (width n) → D)
    (ha : ∀ i, univ.image (a i) = s (b i)) (u : D) :
    RelMap (tableSymbol n true) (signedArgs a u) ↔
      b 0 ∈ p.pos (mask b) ∧ u = t (p.mag (mask b) (b 0)) := by
  have hz : t 0 ≠ t (p.mag (mask b) (b 0)) :=
    ht.ne (p.positive (by simp [mask])).ne
  have h := display b a ha u (t 0)
  have z := display b a ha (t 0) (t 0)
  simp only [report, R, output] at h z
  split_ifs at h z <;> grind

theorem Displays.negative (display : Displays p s t n)
    (ht : Function.Injective t) (b : Fin n → X) (a : Fin n → Fin (width n) → D)
    (ha : ∀ i, univ.image (a i) = s (b i)) (u : D) :
    RelMap (tableSymbol n false) (signedArgs a u) ↔
      b 0 ∉ p.pos (mask b) ∧ u = t (p.mag (mask b) (b 0)) := by
  have hz : t 0 ≠ t (p.mag (mask b) (b 0)) :=
    ht.ne (p.positive (by simp [mask])).ne
  have h := display b a ha (t 0) u
  have z := display b a ha (t 0) (t 0)
  simp only [report, R, output] at h z
  split_ifs at h z <;> grind

theorem Displays.edge (display : Displays p s t n)
    (ht : Function.Injective t) (x : X) (a : Fin (width n) → D)
    (ha : univ.image a = s x) :
    RelMap (tableSymbol n true) (signedArgs (fun _ : Fin n => a) (t 1)) := by
  apply (display.positive ht (fun _ => x) (fun _ => a) (fun _ => ha) _).mpr
  have hm : mask (fun _ : Fin n => x) = {x} := by ext; simp [mask, eq_comm]
  simp [hm, (singleton p x).1, (singleton p x).2]

theorem Displays.unique {q : Signed.Block X} (display : Displays p s t n)
    (other : Displays q s t n) (ht : Function.Injective t)
    (h : Supports.Block n s univ P W .power) (g : Supports.Block n s univ Q U .power)
    (hp : ∀ A, p.part A ↔ A ∈ P) (hq : ∀ A, q.part A ↔ A ∈ Q) : p = q := by
  apply determined p t ht (n := n) (by simpa using h.bound)
  · intro A
    rw [hp, hq, part_iff_closure s h, part_iff_closure s g]
  · intro b u v
    choose a ha using fun i => list_support s h (b i)
    exact (display b a ha u v).symm.trans (other b a ha u v)

end Tuples

end VCSimpler.FO.SignedCode
