module

public import VCSimpler.FO.SignedCode
public import VCSimpler.FO.Unsigned

/-! # Unsigned tables in one relation per level

The two order values give the grade and the entry at the first edge.
Only the tuple packing and vertex representation are shared with the signed code.
-/

@[expose] public section

namespace VCSimpler.FO.UnsignedCode

open Finset TableCode FirstOrder
open SignedCode (width Base Transition pack vertices vertices_pack list_support part_iff_closure)

inductive Level
  | constant | nodes | vertices | marked | similarity | weight | table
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
  | .table => n * width n + 2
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

def tableSymbol (n : ℕ) [NeZero n] : language.Relations (n * width n + 2) := by
  have hn := NeZero.ne n
  match n with
  | 0 => exact False.elim (hn rfl)
  | 1 => exact ⟨⟨1, Level.table⟩, rfl⟩
  | k+2 => exact ⟨⟨k+2, Sum.inl (Level.table)⟩, rfl⟩

def transportSymbol (k : ℕ) :
    language.Relations (1 + width (k+1) + width (k+2)) :=
  ⟨⟨k+2, Sum.inr Transition.transport⟩, rfl⟩


variable {X D : Type} [DecidableEq X] [Fintype X] [DecidableEq D] {n : ℕ} [NeZero n]

/-- Finite data to be recovered before imposing the two block laws. -/
structure Data (X : Type) [DecidableEq X] where
  part : Finset X → Prop
  grade : Finset X → ℕ
  row : Finset X → X → ℕ
  empty : grade ∅ = 0
  bound (B : Finset X) : grade B ≤ B.card
  positive {B x} : x ∈ B → 0 < row B x
  le {B x} : x ∈ B → row B x ≤ grade B
  outside {B x} : x ∉ B → row B x = 0

variable (p : Data X) (s : X → Finset D) (t : ℕ → D)

def R (a : Fin n → X) (u v : D) : Prop :=
  u = t (p.grade (mask a)) ∧ v = t (p.row (mask a) (a 0))

omit [Fintype X] [DecidableEq D] in
theorem diagonal (x : X) (u v : D) :
    R p t (fun _ : Fin n => x) u v ↔ u = t 1 ∧ v = t 1 := by
  have hm : mask (fun _ : Fin n => x) = {x} := by ext; simp [mask, eq_comm]
  have h := p.positive (mem_singleton_self x)
  have l := p.le (mem_singleton_self x)
  have g : p.grade {x} ≤ 1 := by simpa using p.bound {x}
  simp [R, hm, show p.grade {x} = 1 by omega, show p.row {x} x = 1 by omega]

omit [DecidableEq D] in
theorem determined {q : Data X} (ht : Function.Injective t)
    (size : Fintype.card X ≤ n) (parts : ∀ A, p.part A ↔ q.part A)
    (same : ∀ (a : Fin n → X) u v, R p t a u v ↔ R q t a u v) : p = q := by
  have read (B : Finset X) (x : X) (hx : x ∈ B) :
      p.grade B = q.grade B ∧ p.row B x = q.row B x := by
    obtain ⟨a, ha, h₀⟩ := exists_list ((card_le_univ B).trans size) hx
    have r := (same a (t (p.grade (mask a))) (t (p.row (mask a) (a 0)))).mp ⟨rfl,rfl⟩
    simpa only [R,ha,h₀,ht.eq_iff] using r
  have eqG : p.grade = q.grade := by
    funext B
    rcases eq_empty_or_nonempty B with rfl | ⟨x,hx⟩
    · rw [p.empty,q.empty]
    · exact (read B x hx).1
  have eqR : p.row = q.row := by
    funext B x
    by_cases hx : x ∈ B
    · exact (read B x hx).2
    · rw [p.outside hx, q.outside hx]
  have eqP : p.part = q.part := funext fun A => propext (parts A)
  cases p
  cases q
  dsimp only at eqP eqG eqR
  cases eqP
  cases eqG
  cases eqR
  rfl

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

omit [Fintype X] in
theorem tupleR_pack (a : Fin n → Fin (width n) → D) (u v : D) :
    tupleR p s t (pack a u v) ↔
      ∃ b : Fin n → X, (∀ i, univ.image (a i) = s (b i)) ∧ R p t b u v := by
  simp only [tupleR, vertices_pack]
  simp [pack, Fin.append_right]

omit [Fintype X] in
/-- Reordering vertices independently on each listed edge leaves the test
unchanged. In particular it reads the grade and entry of the given list. -/
theorem tupleR_iff (inj : Function.Injective s) {b : Fin n → X}
    {a : Fin n → Fin (width n) → D} (ha : ∀ i, univ.image (a i) = s (b i)) (u v : D) :
    tupleR p s t (pack a u v) ↔ R p t b u v := by
  rw [tupleR_pack]
  constructor
  · rintro ⟨c, hc, h⟩
    have eq : c = b := funext fun i => inj ((hc i).symm.trans (ha i))
    rwa [← eq]
  · exact fun h => ⟨b, ha, h⟩

omit [Fintype X] in
/-- The diagonal is the edge test, including its failure on nonedges. -/
theorem edge_iff (a : Fin (width n) → D) :
    tupleR p s t (pack (fun _ : Fin n => a) (t 1) (t 1)) ↔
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

/-- After identifying edges by their supports, equality of the raw table
relations determines the unsigned data, even with different padding places. -/
theorem determined_of_tupleR {q : Data X} (ht : Function.Injective t)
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

/-- The local part of the diagram axiom on a fixed vertex union. -/
def Displays (n : ℕ) [NeZero n] :=
  ∀ (b : Fin n → X) (a : Fin n → Fin (width n) → D),
    (∀ i, univ.image (a i) = s (b i)) → ∀ u v,
      RelMap (tableSymbol n) (pack a u v) ↔ R p t b u v

theorem Displays.unique {q : Data X} (ht : Function.Injective t)
    (h : Supports.Block n s univ P W .power) (g : Supports.Block n s univ Q U .power)
    (hp : ∀ A, p.part A ↔ A ∈ P) (hq : ∀ A, q.part A ↔ A ∈ Q)
    (d : Displays p s t n) (e : Displays q s t n) : p = q :=
  by
    apply determined p t ht (n := n) (by simpa using h.bound)
    · intro A
      rw [hp, hq, part_iff_closure s h, part_iff_closure s g]
    · intro b u v
      choose a ha using fun i => list_support s h (b i)
      exact (d b a ha u v).symm.trans (e b a ha u v)

end VCSimpler.FO.UnsignedCode
