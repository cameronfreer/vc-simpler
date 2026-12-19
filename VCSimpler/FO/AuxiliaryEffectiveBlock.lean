module

public import VCSimpler.FO.AuxiliaryEffectiveDiagram
public import VCSimpler.FO.UnsignedAdmissionFinite
public import Mathlib.Data.List.GetD
public import TauCeti.Computability.Primrec.FiniteSet

/-! # Uniform finite codes for unsigned blocks

A subset of a finite ordinal is a bit mask. Columns zero and one contain
the closed-set flag and grade. Column x+2 contains the row at x.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveBlock

open UnsignedCode Finset Primrec
open EffectiveDiagram (tuples mem_tuples primrec_tuples)

variable {n m : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

/-- Bounded quantifiers used in the uniform tests. -/
def every (l : List α) (p : α → Prop) : Prop := ∀ x ∈ l, p x

def anyOf (l : List α) (p : α → Prop) : Prop := ∃ x ∈ l, p x

theorem prEvery {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : PrimrecPred fun t : β × α => p t.2 t.1) :
    PrimrecPred fun a => every (l a) (p a) :=
  hp.primrecRel.forall_mem_list.comp hl Primrec.id

theorem prAny {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : PrimrecPred fun t : β × α => p t.2 t.1) :
    PrimrecPred fun a => anyOf (l a) (p a) :=
  hp.primrecRel.exists_mem_list.comp hl Primrec.id

theorem prImp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a → q a :=
  (hp.not.or hq).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

theorem prIff {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a ↔ q a :=
  ((prImp hp hq).and (prImp hq hp)).of_eq fun _ => iff_iff_implies_and_implies.symm

theorem every_range (n : ℕ) (p : ℕ → Prop) :
    every (List.range n) p ↔ ∀ i : Fin n, p i.val := by
  simp [every, Fin.forall_iff]

def valEmb (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

def mask (s : Finset (Fin n)) : ℕ := equivBitIndices.symm (s.map (valEmb n))

def size (b : ℕ) := (equivBitIndices b).card
def full (n : ℕ) := equivBitIndices.symm (range n)
def masks (n : ℕ) := List.range (2^n)

theorem size_mask (B : Finset (Fin n)) : size (mask B) = B.card := by
  rw [size, mask, Equiv.apply_symm_apply, card_map]

theorem mask_empty : mask (∅ : Finset (Fin n)) = 0 := by
  simp [mask, equivBitIndices_symm_apply]

theorem mask_single (i : Fin n) : mask {i} = 2^i.val := by
  simp [mask, equivBitIndices_symm_apply, valEmb]

theorem mask_full : mask (univ : Finset (Fin n)) = full n := by
  unfold mask full
  congr 1
  ext x
  simp [valEmb, Fin.exists_iff]

theorem mask_eq {A B : Finset (Fin n)} : mask A = mask B ↔ A = B := by
  simp only [mask, equivBitIndices.symm.injective.eq_iff, map_inj]

theorem mask_inter (A B : Finset (Fin n)) : mask A &&& mask B = mask (A ∩ B) := by
  apply equivBitIndices.injective
  simp only [equivBitIndices_land, mask, Equiv.apply_symm_apply, map_inter]

theorem mask_mem (B : Finset (Fin n)) (x : Fin n) :
    x.val ∈ equivBitIndices (mask B) ↔ x ∈ B := by
  change valEmb n x ∈ equivBitIndices (mask B) ↔ _
  rw [mask, Equiv.apply_symm_apply, mem_map']

theorem mask_lt (B : Finset (Fin n)) : mask B < 2^n := by
  have hr : ∑ i ∈ range n, 2^i < (2:ℕ)^n := by
    clear B
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; omega
  rw [mask, equivBitIndices_symm_apply]
  apply lt_of_le_of_lt _ hr
  apply sum_le_sum_of_subset
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_map.mp hx
  exact mem_range.mpr y.isLt

theorem mask_surj {b : ℕ} (hb : b < 2^n) : ∃ B : Finset (Fin n), mask B = b := by
  refine ⟨univ.filter fun x => x.val ∈ equivBitIndices b, ?_⟩
  apply equivBitIndices.injective
  rw [mask, Equiv.apply_symm_apply]
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hy).2
  · intro hx
    have hx' : b.testBit x = true := by simpa using hx
    have lt : x < n := by
      by_contra! h
      exact hb.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
        (Nat.ge_two_pow_of_testBit hx'))
    exact mem_map.mpr ⟨⟨x,lt⟩, mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

theorem every_masks (n : ℕ) (p : ℕ → Prop) :
    every (masks n) p ↔ ∀ B : Finset (Fin n), p (mask B) := by
  rw [masks, every_range]
  refine ⟨fun h B => h ⟨_,mask_lt B⟩, fun h x => ?_⟩
  obtain ⟨B,hB⟩ := mask_surj x.isLt
  exact hB ▸ h B

theorem any_masks (n : ℕ) (p : ℕ → Prop) :
    anyOf (masks n) p ↔ ∃ B : Finset (Fin n), p (mask B) := by
  rw [← not_iff_not]
  simp only [anyOf, not_exists, not_and]
  exact every_masks n (fun x => ¬p x)

abbrev Code := List ℕ

def part (c : Code) (b : ℕ) := c.getD (Nat.pair b 0) 0 = 1
def grade (c : Code) (b : ℕ) := c.getD (Nat.pair b 1) 0
def row (c : Code) (b x : ℕ) := c.getD (Nat.pair b (x+2)) 0

def candidates (n : ℕ) := tuples (n+2) (Nat.pair (2^n) (n+2))

theorem primrec_candidates : Primrec candidates :=
  primrec_tuples.comp (nat_add.comp Primrec.id (const 2))
    (Primrec₂.natPair.comp (nat_pow.comp (const 2) Primrec.id)
      (nat_add.comp Primrec.id (const 2)))

structure Represents (c : Code) (p : Data (Fin n)) : Prop where
  part_eq (B) : part c (mask B) ↔ p.part B
  grade_eq (B) : grade c (mask B) = p.grade B
  row_eq (B) (x : Fin n) : row c (mask B) x.val = p.row B x

theorem exists_code (p : Data (Fin n)) : ∃ c ∈ candidates n, Represents c p := by
  classical
  let entry (b i : ℕ) :=
    let B := univ.filter fun x : Fin n => x.val ∈ equivBitIndices b
    match i with
    | 0 => if p.part B then 1 else 0
    | 1 => p.grade B
    | x+2 => if h : x < n then p.row B ⟨x,h⟩ else 0
  let l := Nat.pair (2^n) (n+2)
  let c := List.ofFn fun i : Fin l => entry (Nat.unpair i.val).1 (Nat.unpair i.val).2
  have hB (B : Finset (Fin n)) :
      (univ.filter fun x : Fin n => x.val ∈ equivBitIndices (mask B)) = B := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mask_mem]
  have get (B : Finset (Fin n)) (i : ℕ) (hi : i < n+2) :
      c.getD (Nat.pair (mask B) i) 0 = entry (mask B) i := by
    have h : Nat.pair (mask B) i < c.length := by
      rw [show c.length = l from List.length_ofFn]
      exact (Nat.pair_lt_pair_left i (mask_lt B)).trans (Nat.pair_lt_pair_right _ hi)
    rw [List.getD_eq_getElem _ _ h]
    simp only [c, List.getElem_ofFn, Fin.val_mk]
    rw [Nat.unpair_pair]
  refine ⟨c, mem_tuples.mpr ⟨List.length_ofFn, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hi
    dsimp only
    generalize (Nat.unpair j.val).1 = b
    generalize (Nat.unpair j.val).2 = k
    let B := univ.filter fun x : Fin n => x.val ∈ equivBitIndices b
    have g : p.grade B ≤ n := (p.bound B).trans (by simpa using card_le_univ B)
    match k with
    | 0 => change (if p.part B then 1 else 0) < n+2; split <;> omega
    | 1 => exact Nat.lt_of_le_of_lt g (by omega)
    | x+2 =>
      change (if h : x < n then p.row B ⟨x,h⟩ else 0) < n+2
      split
      next h =>
        by_cases hx : (⟨x,h⟩ : Fin n) ∈ B
        · exact (p.le hx).trans_lt (by omega)
        · rw [p.outside hx]; omega
      next => omega
  · constructor
    · intro B
      rw [part, get B 0 (by omega)]
      simp only [entry, hB]
      simp
    · intro B
      rw [grade, get B 1 (by omega)]
      simp only [entry, hB]
    · intro B x
      rw [row, get B (x.val+2) (by omega)]
      simp only [entry, hB]
      simp

/-- Numerical bounds required before the two block laws can be tested. -/
def Valid (n : ℕ) (c : Code) : Prop :=
  grade c 0 = 0 ∧
  (every (masks n) fun b => grade c b ≤ size b) ∧
  every (masks n) fun b => every (List.range n) fun x =>
    (x ∈ equivBitIndices b → 0 < row c b x ∧ row c b x ≤ grade c b) ∧
    (x ∉ equivBitIndices b → row c b x = 0)

theorem valid_iff {c : Code} : Valid n c ↔ ∃ p : Data (Fin n), Represents c p := by
  simp only [Valid, every_masks, every_range, mask_mem, size_mask]
  constructor
  · rintro ⟨he,hg,hr⟩
    refine ⟨⟨fun B => part c (mask B), fun B => grade c (mask B),
      fun B x => row c (mask B) x.val, by rw [mask_empty,he], hg,
      fun {B x} h => ((hr B x).1 h).1, fun {B x} h => ((hr B x).1 h).2,
      fun {B x} h => (hr B x).2 h⟩, fun _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨p,hp⟩
    rw [← mask_empty (n := n), hp.grade_eq, p.empty]
    simp only [hp.grade_eq, hp.row_eq]
    exact ⟨rfl, p.bound, fun _ _ => ⟨fun h => ⟨p.positive h,p.le h⟩, p.outside⟩⟩

theorem prFst {γ : Type} {f : α → β × γ} [Primcodable γ] (h : Primrec f) :
    Primrec fun x => (f x).1 := fst.comp h

theorem prSnd {γ : Type} {f : α → β × γ} [Primcodable γ] (h : Primrec f) :
    Primrec fun x => (f x).2 := snd.comp h

theorem prMasks {f : α → ℕ} (h : Primrec f) : Primrec fun x => masks (f x) :=
  list_range.comp (nat_pow.comp (const 2) h)

theorem prRow {c : α → Code} {b x : α → ℕ} (hc : Primrec c) (hb : Primrec b)
    (hx : Primrec x) : Primrec fun t => row (c t) (b t) (x t) :=
  (list_getD 0).comp hc (Primrec₂.natPair.comp hb (nat_add.comp hx (const 2)))

theorem prGrade {c : α → Code} {b : α → ℕ} (hc : Primrec c) (hb : Primrec b) :
    Primrec fun t => grade (c t) (b t) :=
  (list_getD 0).comp hc (Primrec₂.natPair.comp hb (const 1))

theorem prPart {c : α → Code} {b : α → ℕ} (hc : Primrec c) (hb : Primrec b) :
    PrimrecPred fun t => part (c t) (b t) :=
  Primrec.eq.comp ((list_getD 0).comp hc (Primrec₂.natPair.comp hb (const 0))) (const 1)

theorem prSize {f : α → ℕ} (h : Primrec f) : Primrec fun x => size (f x) :=
  card_equivBitIndices.comp h

theorem prAnd {f g : α → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec fun x => f x &&& g x := nat_land.comp h k

theorem prFull {f : α → ℕ} (h : Primrec f) : Primrec fun x => full (f x) :=
  equivBitIndices_symm_range.comp h

theorem prMem {f g : α → ℕ} (h : Primrec f) (k : Primrec g) :
    PrimrecPred fun x => f x ∈ equivBitIndices (g x) := mem_equivBitIndices.comp k h

theorem prId : Primrec (fun x : α => x) := Primrec.id

macro "block_step" : tactic =>
  `(tactic| first
    | exact prId | apply Primrec.const
    | apply PrimrecPred.and | apply PrimrecPred.or | apply prEvery | apply prAny
    | apply PrimrecPred.not | apply prImp | apply prIff
    | apply prPart | apply prMem
    | apply Primrec.eq.comp | apply nat_le.comp | apply nat_lt.comp
    | apply prFst | apply prSnd | apply prRow | apply prGrade | apply prAnd
    | apply prSize | apply prFull | apply prMasks
    | apply list_range.comp | apply nat_pow.comp | apply nat_add.comp)

set_option maxHeartbeats 800000 in
theorem primrec_valid : PrimrecRel Valid := by
  change PrimrecPred (fun x : ℕ × Code => Valid x.1 x.2)
  unfold Valid
  with_reducible repeat' block_step

end VCSimpler.FO.Auxiliary.EffectiveBlock
