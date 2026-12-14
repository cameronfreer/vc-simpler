module

public import VCSimpler.FO.AuxiliaryFinite
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.OfFn

/-! # Primitive recursive unmarked signatures for the S5 diagrams

A symbol is represented by its arity and the stock code used by the
auxiliary language. We retain the incoming transition at each level
after the first, and omit just the mark predicates.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec

open UnsignedCode (Level stock)
open SignedCode (Base Transition)

abbrev Symbol := ℕ × ℕ
abbrev Atom := Symbol × List ℕ
abbrev Table := List Atom
abbrev Relation := Σ k, lang.Relations k

def symbolCode (s : Relation) : Symbol := (s.1, encode s.2.val)

theorem encode_symbolCode (s : Relation) : encode (symbolCode s) = encode s := rfl

theorem symbolCode_injective : Function.Injective symbolCode := by
  intro a b h
  apply Encodable.encode_injective
  rw [← encode_symbolCode,← encode_symbolCode,h]

def pack (n : ℕ) (s : stock n) : Relation := ⟨_,⟨⟨n,s⟩,rfl⟩⟩

def tags : (n : ℕ) → List (stock n)
  | 0 => [Base.order, Base.lt, Base.initial]
  | 1 => [Level.constant, .nodes, .vertices, .similarity, .weight, .table]
  | _+2 => [.inl Level.constant, .inl .nodes, .inl .vertices, .inl .similarity,
      .inl .weight, .inl .table, .inr Transition.parent, .inr .transport]

theorem mem_tags (n : ℕ) (s : stock n) : s ∈ tags n ↔ Unmarked n s := by
  match n with
  | 0 =>
    suffices ∀ a : Base, a ∈ [Base.order,.lt,.initial] from iff_of_true (this s) trivial
    intro a; cases a <;> simp
  | 1 =>
    suffices ∀ s : Level, s ∈ ([.constant,.nodes,.vertices,.similarity,.weight,.table] : List Level) ↔
      s ≠ Level.marked from this s
    intro s; cases s <;> simp
  | _+2 =>
    suffices ∀ s : Level ⊕ Transition, s ∈ ([.inl .constant, .inl .nodes, .inl .vertices, .inl .similarity,
      .inl .weight, .inl .table, .inr .parent, .inr .transport] : List (Level ⊕ Transition)) ↔
      s ≠ Sum.inl Level.marked from this s
    intro s; cases s with
    | inl a => cases a <;> simp
    | inr a => cases a <;> simp

def level (n : ℕ) : List Symbol := (tags n).map fun s => symbolCode (pack n s)

def symbols (h : ℕ) : List Symbol := (List.range (h+1)).flatMap level

theorem mem_symbols (h : ℕ) (x : Symbol) :
    x ∈ symbols h ↔ ∃ s ∈ unmarkedSymbols h, symbolCode s = x := by
  simp only [symbols,List.mem_flatMap,List.mem_range,level,List.mem_map,mem_tags]
  constructor
  · rintro ⟨n,hn,r,hr,rfl⟩
    exact ⟨pack n r,(mem_unmarkedSymbols _ _).mpr ⟨Nat.le_of_lt_succ hn,hr⟩,rfl⟩
  · rintro ⟨⟨_,⟨⟨n,r⟩,rfl⟩⟩,hmem,rfl⟩
    obtain ⟨hn,hr⟩ := (mem_unmarkedSymbols _ _).mp hmem
    exact ⟨n,Nat.lt_succ_of_le hn,r,hr,rfl⟩

theorem symbolCode_mem (h : ℕ) (s : Relation) :
    symbolCode s ∈ symbols h ↔ s ∈ unmarkedSymbols h := by
  rw [mem_symbols]
  simp only [symbolCode_injective.eq_iff,exists_eq_right]

theorem primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec₂ (fun i a : ℕ => (i+1)*a) :=
    to₂ (nat_mul.comp (succ.comp fst) snd)
  apply (nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((n+1) * ·) ih

theorem primrec_width : Primrec (Supports.Rule.width .factorial) :=
  nat_mul.comp .id primrec_factorial

private theorem primrec_tag (a : Level ⊕ Transition) :
    Primrec (fun n => symbolCode (pack (n+2) a)) := by
  have two : Primrec (fun n : ℕ => n+2) := succ.comp succ
  have tag : Primrec (fun n : ℕ => Nat.pair (n+2) (encode a)) :=
    Primrec₂.natPair.comp two (const _)
  apply Primrec.pair _ tag
  cases a with
  | inl v =>
    cases v
    · exact const 1
    · exact const 1
    · exact const 1
    · exact const 1
    · exact const 3
    · exact const 3
    · exact nat_add.comp (nat_mul.comp two (primrec_width.comp two)) (const 2)
  | inr v =>
    cases v with
    | parent => exact const 2
    | transport => exact nat_add.comp (nat_add.comp (const 1)
        (primrec_width.comp succ)) (primrec_width.comp two)

theorem primrec_level : Primrec level := by
  have high : Primrec (fun n : ℕ => level (n+2)) := by
    change Primrec (fun n => (tags 2).map fun a => symbolCode (pack (n+2) a))
    generalize tags 2 = l
    induction l with
    | nil => exact const []
    | cons a l ih => exact list_cons.comp (primrec_tag a) ih
  apply (nat_casesOn₁ (level 0) (nat_casesOn₁ (level 1) high)).of_eq
  rintro (_|_|n) <;> rfl

theorem primrec_symbols : Primrec symbols :=
  list_flatMap (list_range.comp succ) (to₂ (primrec_level.comp snd))

/-- All k-tuples on n positions, without an injectivity constraint. -/
def tuples (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [ [] ]
  | k+1 => (tuples n k).flatMap fun xs => (List.range n).map fun i => i :: xs

theorem primrec_tuples : Primrec₂ tuples := by
  let g := fun (n : ℕ) (p : ℕ × List (List ℕ)) =>
    p.2.flatMap fun xs => (List.range n).map fun i => i :: xs
  have hg : Primrec₂ g := by
    unfold g
    exact to₂ (list_flatMap (snd.comp snd) (to₂
      (list_map (list_range.comp (fst.comp fst)) (to₂ (list_cons.comp snd (snd.comp fst))))))
  apply (nat_rec (const [ [] ]) hg).of_eq
  intro n k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tuples]
    exact congrArg (fun l => g n (k,l)) ih

theorem mem_tuples {n k : ℕ} {l : List ℕ} :
    l ∈ tuples n k ↔ l.length = k ∧ ∀ i ∈ l, i < n := by
  induction k generalizing l with
  | zero => cases l <;> simp [tuples]
  | succ k ih =>
    rw [tuples,List.mem_flatMap]
    constructor
    · rintro ⟨xs,hx,hi⟩
      obtain ⟨i,hri,rfl⟩ := List.mem_map.mp hi
      obtain ⟨len,b⟩ := ih.mp hx
      simp only [List.length_cons,len,List.forall_mem_cons,true_and]
      exact ⟨List.mem_range.mp hri,b⟩
    · rintro ⟨len,b⟩
      cases l with
      | nil => simp at len
      | cons i xs =>
        refine ⟨xs,ih.mpr ⟨Nat.succ.inj len,fun j h => b _ (List.mem_cons_of_mem _ h)⟩,?_⟩
        exact List.mem_map.mpr ⟨i,List.mem_range.mpr (b i (by simp)),rfl⟩

def atoms (h n : ℕ) : Table :=
  (symbols h).flatMap fun s => (tuples n s.1).map fun l => (s,l)

theorem primrec_atoms : Primrec₂ atoms :=
  to₂ (list_flatMap (primrec_symbols.comp fst) (to₂
    (list_map (primrec_tuples.comp (snd.comp fst) (fst.comp snd))
      (to₂ (Primrec.pair (snd.comp fst) snd)))))

theorem mem_atoms {h n : ℕ} {x : Atom} :
    x ∈ atoms h n ↔ x.1 ∈ symbols h ∧ x.2.length = x.1.1 ∧ ∀ j ∈ x.2, j < n := by
  rcases x with ⟨s,l⟩
  simp [atoms,mem_tuples]

def tables (h n : ℕ) : List Table := (atoms h n).sublists'

theorem primrec_sublists {α : Type} [Primcodable α] :
    Primrec (List.sublists' : List α → List (List α)) := by
  let g := fun (_ : List α) (p : α × List (List α)) => p.2 ++ p.2.map (List.cons p.1)
  have hg : Primrec₂ g :=
    to₂ (list_append.comp (snd.comp snd) (list_map (snd.comp snd)
      (to₂ (list_cons.comp (fst.comp (snd.comp fst)) snd))))
  apply (list_foldr .id (const [ [] ]) hg).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [id_eq,List.foldr_cons,List.sublists'_cons,g] at *
    rw [ih]

theorem primrec_tables : Primrec₂ tables := to₂ (primrec_sublists.comp primrec_atoms)

def holds (T : Table) (a : Atom) : Bool := T.any fun b => decide (b = a)

theorem primrec_holds : Primrec₂ holds :=
  to₂ (list_any fst (to₂ (Primrec.eq.decide.comp snd (snd.comp fst))))

@[simp] theorem holds_iff (T : Table) (a : Atom) : holds T a = true ↔ a ∈ T := by
  simp [holds]

theorem valid_atom {h n : ℕ} {T : Table} (ht : T ∈ tables h n) {a : Atom} (ha : a ∈ T) :
    a ∈ atoms h n := (List.mem_sublists'.mp ht).subset ha


end VCSimpler.FO.Auxiliary.EffectiveDiagram
