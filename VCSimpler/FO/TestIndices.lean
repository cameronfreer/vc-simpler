module

public import Mathlib.Basic.Countable.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Encodable.Pi

/-! # Indexing triangle tests by symbol, sign and equality pattern

A pattern sends each position to the first occurrence of its argument.
Its fixed points, in increasing order, are the positions read from the
initial segment of a test. The remaining centers are padding.
-/

@[expose] public section

namespace VCSimpler.FO.TestIndices

open FirstOrder Finset

universe u v

variable {n : ℕ} {X Y : Type*}

/-- A regressive idempotent is the least-representative map of its fibers. -/
def Pattern (n : ℕ) := {p : Fin n → Fin n // ∀ i, p i ≤ i ∧ p (p i) = p i}

instance (n : ℕ) : Encodable (Pattern n) := by
  unfold Pattern
  infer_instance

namespace Pattern

variable (p : Pattern n)

def first (i : Fin n) : Fin n := p.val i

theorem first_le (i : Fin n) : p.first i ≤ i := (p.property i).1

@[simp] theorem first_first (i : Fin n) : p.first (p.first i) = p.first i :=
  (p.property i).2

def positions : Finset (Fin n) := univ.filter fun i => p.first i = i

abbrev arity := p.positions.card

def position : Fin p.arity ↪o Fin n := p.positions.orderEmbOfFin rfl

def slots (i : Fin n) : Fin p.arity :=
  (p.positions.orderIsoOfFin rfl).symm ⟨p.first i, mem_filter.mpr ⟨mem_univ _, p.first_first i⟩⟩

@[simp] theorem position_slots (i : Fin n) : p.position (p.slots i) = p.first i := by
  unfold position slots
  rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

@[simp] theorem first_position (j : Fin p.arity) : p.first (p.position j) = p.position j :=
  (mem_filter.mp (p.positions.orderEmbOfFin_mem rfl j)).2

@[simp] theorem slots_position (j : Fin p.arity) : p.slots (p.position j) = j :=
  p.position.injective (by simp)

theorem slots_surjective : Function.Surjective p.slots := fun j => ⟨_, p.slots_position j⟩

theorem slots_eq_iff (i j : Fin n) : p.slots i = p.slots j ↔ p.first i = p.first j := by
  rw [← p.position.injective.eq_iff, position_slots, position_slots]

def extract (x : Fin n → X) : Fin p.arity → X := x ∘ p.position

def expand (w : Fin p.arity → X) : Fin n → X := w ∘ p.slots

@[simp] theorem extract_expand (w : Fin p.arity → X) : p.extract (p.expand w) = w := by
  funext j
  simp [extract, expand]

end Pattern

/-- The first occurrence is obtained by minimizing the index, without an order on X. -/
noncomputable def firstIndex (x : Fin n → X) (i : Fin n) : Fin n := by
  classical
  exact (univ.filter fun j => x j = x i).min' ⟨i, by simp⟩

theorem firstIndex_spec (x : Fin n → X) (i : Fin n) :
    x (firstIndex x i) = x i ∧ ∀ j, x j = x i → firstIndex x i ≤ j := by
  classical
  unfold firstIndex
  exact ⟨(mem_filter.mp (min'_mem (univ.filter fun j => x j = x i) ⟨i, by simp⟩)).2,
    fun j h => min'_le _ _ (mem_filter.mpr ⟨mem_univ j, h⟩)⟩

theorem firstIndex_eq_iff (x : Fin n → X) (i j : Fin n) :
    firstIndex x i = firstIndex x j ↔ x i = x j := by
  have hi := firstIndex_spec x i
  have hj := firstIndex_spec x j
  exact ⟨fun h => hi.1.symm.trans ((congrArg x h).trans hj.1),
    fun h => le_antisymm (hi.2 _ (hj.1.trans h.symm)) (hj.2 _ (hi.1.trans h))⟩

noncomputable def pattern (x : Fin n → X) : Pattern n :=
  ⟨firstIndex x, fun i => ⟨(firstIndex_spec x i).2 i rfl,
    (firstIndex_eq_iff x _ _).mpr (firstIndex_spec x i).1⟩⟩

theorem pattern_slots_eq_iff (x : Fin n → X) (i j : Fin n) :
    (pattern x).slots i = (pattern x).slots j ↔ x i = x j :=
  ((pattern x).slots_eq_iff i j).trans (firstIndex_eq_iff x i j)

theorem pattern_eq_iff (x : Fin n → X) (y : Fin n → Y) :
    pattern x = pattern y ↔ ∀ i j, x i = x j ↔ y i = y j := by
  constructor
  · intro h i j
    rw [← pattern_slots_eq_iff, ← pattern_slots_eq_iff y, h]
  · intro h
    apply Subtype.ext
    funext i
    exact le_antisymm ((firstIndex_spec x i).2 _ ((h _ _).mpr (firstIndex_spec y i).1))
      ((firstIndex_spec y i).2 _ ((h _ _).mp (firstIndex_spec x i).1))

/-- Every pattern is realized by expanding any injective list of its arity. -/
theorem pattern_expand (p : Pattern n) {w : Fin p.arity → X} (hw : Function.Injective w) :
    pattern (p.expand w) = p := by
  apply Subtype.ext
  funext i
  change firstIndex (p.expand w) i = p.first i
  have h := firstIndex_spec (p.expand w) i
  apply le_antisymm
  · apply h.2
    exact congrArg w ((p.slots_eq_iff _ _).mpr (p.first_first i))
  · have e := (p.slots_eq_iff _ _).mp (hw h.1)
    exact e ▸ p.first_le (firstIndex (p.expand w) i)

theorem pattern_map (x : Fin n → X) {f : X → Y} (hf : Function.Injective f) :
    pattern (f ∘ x) = pattern x :=
  (pattern_eq_iff _ _).mpr fun _ _ => hf.eq_iff

/-- The distinct arguments, listed in order of first occurrence. -/
noncomputable def arguments (x : Fin n → X) := (pattern x).extract x

theorem arguments_injective (x : Fin n → X) : Function.Injective (arguments x) := by
  intro i j h
  simpa using (pattern_slots_eq_iff x ((pattern x).position i) ((pattern x).position j)).mpr h

theorem reconstruct (x : Fin n → X) : (pattern x).expand (arguments x) = x := by
  funext i
  change x ((pattern x).position ((pattern x).slots i)) = x i
  rw [Pattern.position_slots]
  exact (firstIndex_spec x i).1

theorem arguments_map (x : Fin n → X) {f : X → Y} (hf : Function.Injective f) :
    List.ofFn (arguments (f ∘ x)) = (List.ofFn (arguments x)).map f := by
  unfold arguments
  rw [pattern_map x hf, List.map_ofFn]
  rfl

/-- Naturality in tuple form, transporting the input position along the arity equality. -/
theorem arguments_map_apply (x : Fin n → X) {f : X → Y} (hf : Function.Injective f)
    (i : Fin (pattern x).arity) :
    arguments (f ∘ x) (Fin.cast (congrArg Pattern.arity (pattern_map x hf).symm) i) =
      f (arguments x i) := by
  suffices aux : ∀ (p : Pattern n) (h : pattern x = p),
      p.extract (f ∘ x) (Fin.cast (congrArg Pattern.arity h) i) = f (arguments x i) from
    aux _ (pattern_map x hf).symm
  rintro _ rfl
  rfl

/-- An index for either literal of a relation, including nullary relations. -/
structure Atom (L : Language.{u,v}) where
  n : ℕ
  symbol : L.Relations n
  /-- True for the positive test, false for its negation. -/
  sign : Bool
  pattern : Pattern n

namespace Atom

variable {L : Language.{u,v}}

def arity (a : Atom L) := a.pattern.arity

def slots (a : Atom L) : Fin a.n → Fin a.arity := a.pattern.slots

noncomputable def ofTuple (R : L.Relations n) (sign : Bool) (x : Fin n → X) : Atom L :=
  ⟨n, R, sign, TestIndices.pattern x⟩

theorem ofTuple_map (R : L.Relations n) (sign : Bool) (x : Fin n → X)
    {f : X → Y} (hf : Function.Injective f) :
    ofTuple R sign (f ∘ x) = ofTuple R sign x := by
  unfold ofTuple
  rw [pattern_map x hf]

theorem slots_surjective (a : Atom L) : Function.Surjective a.slots :=
  a.pattern.slots_surjective

theorem reconstruct (R : L.Relations n) (sign : Bool) (x : Fin n → X) :
    arguments x ∘ (ofTuple R sign x).slots = x :=
  TestIndices.reconstruct x

theorem ofTuple_expand (a : Atom L) {w : Fin a.arity → X} (hw : Function.Injective w) :
    ofTuple a.symbol a.sign (w ∘ a.slots) = a := by
  change mk a.n a.symbol a.sign (TestIndices.pattern (a.pattern.expand w)) = a
  rw [pattern_expand a.pattern hw]

theorem ofTuple_eq_iff (R : L.Relations n) (b c : Bool) (x : Fin n → X) (y : Fin n → Y) :
    ofTuple R b x = ofTuple R c y ↔ b = c ∧ ∀ i j, x i = x j ↔ y i = y j := by
  simp [ofTuple, pattern_eq_iff]

variable [∀ n, Encodable (L.Relations n)]

/-- Tests are numbered using the supplied symbol codes, including the
sign and the complete repetition pattern of the arguments. -/
instance : Encodable (Atom L) :=
  Encodable.ofEquiv (Σ n, L.Relations n × Bool × Pattern n)
    { toFun := fun a => ⟨a.n, a.symbol, a.sign, a.pattern⟩
      invFun := fun ⟨n,R,b,p⟩ => ⟨n,R,b,p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def serial (a : Atom L) := Encodable.encode a

/-- At each serial number reserve at least as many places as needed, and
strictly more than at the preceding number. Unused codes impose no bound. -/
def lengthAt (L : Language.{u,v}) [∀ n, Encodable (L.Relations n)] : ℕ → ℕ
  | 0 => 6
  | i + 1 => max (lengthAt L i + 1) ((((Encodable.decode i : Option (Atom L))).map arity).getD 0)

theorem lengthAt_strictMono (L : Language.{u,v}) [∀ n, Encodable (L.Relations n)] :
    StrictMono (lengthAt L) :=
  strictMono_nat_of_lt_succ fun i => by rw [lengthAt]; exact Nat.lt_of_succ_le (le_max_left _ _)

def size (a : Atom L) := lengthAt L (a.serial + 1)

theorem size_injective (L : Language.{u,v}) [∀ n, Encodable (L.Relations n)] :
    Function.Injective (size (L := L)) :=
  fun _ _ h => Encodable.encode_injective (Nat.succ.inj ((lengthAt_strictMono L).injective h))

theorem six_le_size (a : Atom L) : 6 ≤ a.size :=
  (lengthAt_strictMono L).monotone (Nat.zero_le _)

theorem arity_le_size (a : Atom L) : a.arity ≤ a.size := by
  rw [size, lengthAt, serial, Encodable.encodek]
  exact le_max_right _ _

theorem size_lt_of_serial_lt {a b : Atom L} (h : a.serial < b.serial) : a.size < b.size :=
  lengthAt_strictMono L (Nat.succ_lt_succ h)

theorem size_ofTuple_eq_iff (R : L.Relations n) (b c : Bool) (x : Fin n → X) (y : Fin n → Y) :
    (ofTuple R b x).size = (ofTuple R c y).size ↔
      b = c ∧ ∀ i j, x i = x j ↔ y i = y j :=
  (size_injective L).eq_iff.trans (ofTuple_eq_iff R b c x y)

/-- Reading the distinct initial centers of a padded test and repeating
them according to the slots recovers the original relation tuple. -/
theorem reconstruct_prefix (R : L.Relations n) (sign : Bool) (x : Fin n → X)
    (c : Fin (ofTuple R sign x).size → X)
    (prefix_eq : c ∘ Fin.castLE (ofTuple R sign x).arity_le_size = arguments x) :
    (c ∘ Fin.castLE (ofTuple R sign x).arity_le_size) ∘ (ofTuple R sign x).slots = x := by
  rw [prefix_eq]
  exact reconstruct R sign x

end Atom

end VCSimpler.FO.TestIndices
