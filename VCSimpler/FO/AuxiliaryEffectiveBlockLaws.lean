module

public import VCSimpler.FO.AuxiliaryEffectiveBlock

/-! # Primitive recursive tests for reductions, row legality and lifts -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveBlock

open UnsignedCode Finset Primrec
open EffectiveDiagram (tuples mem_tuples primrec_tuples)

variable {n m : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

variable {c : Code} {p : Data (Fin n)}

def Sub (a b : ℕ) : Prop := a &&& b = a

theorem sub_mask (A B : Finset (Fin n)) : Sub (mask A) (mask B) ↔ A ⊆ B := by
  rw [Sub, mask_inter, mask_eq, inter_eq_left]

def cut (n : ℕ) (c : Code) (b t : ℕ) :=
  Nat.filterBitIndices b n fun x => decide (t ≤ row c b x)

theorem cut_mask (h : Represents c p) (B : Finset (Fin n)) (t : ℕ) :
    cut n c (mask B) t = mask (p.cuts B t) := by
  apply equivBitIndices.injective
  rw [cut, Nat.equivBitIndices_filterBitIndices]
  ext i
  by_cases hi : i < n
  · let x : Fin n := ⟨i,hi⟩
    change (x.val ∈ _) ↔ (x.val ∈ _)
    rw [mem_filter, mask_mem, mask_mem, h.row_eq, Data.cuts, mem_filter]
    simp [x.isLt]
  · simp only [mem_filter, hi, false_and, and_false, false_iff]
    rw [mask, Equiv.apply_symm_apply]
    intro hh
    obtain ⟨x,_,rfl⟩ := mem_map.mp hh
    exact hi x.isLt

def Reduces (n : ℕ) (c : Code) (b w : ℕ) : Prop :=
  Sub w b ∧ every (masks n) fun a => every (masks n) fun e =>
    part c a → part c e → Sub a e →
    grade c (b &&& a) = grade c (b &&& e) → w &&& a = b &&& a → w &&& e = b &&& e

theorem reduces_iff (h : Represents c p) (B W : Finset (Fin n)) :
    Reduces n c (mask B) (mask W) ↔ Unsigned.Change p.part p.grade B W := by
  simp only [Reduces, every_masks, sub_mask, h.part_eq, mask_inter, h.grade_eq, mask_eq]
  rfl

def RowTest (n : ℕ) (c : Code) (b a : ℕ) : Prop :=
  let j := grade c (b &&& a)
  let r := fun t => cut n c b t &&& a
  ((every (List.range (j+1)) fun t => r t = cut n c (b &&& a) t) ∨
    (every (List.range (j+1)) fun t => r t = b &&& a)) ∧
  Reduces n c (b &&& a) (r j) ∧
  every (List.range (grade c b + 1)) fun t => j ≤ t → Reduces n c (r t) (r (t+1))

theorem rowTest_iff (h : Represents c p) (B A : Finset (Fin n)) :
    RowTest n c (mask B) (mask A) ↔ AdmissionSearch.RowTest p B A := by
  simp only [RowTest, every_range, mask_inter, h.grade_eq, cut_mask h, mask_eq, reduces_iff h]
  rfl

def LiftTest (n : ℕ) (c : Code) (b a : ℕ) : Prop :=
  every (masks n) fun r => Reduces n c (b &&& a) r →
    anyOf (masks n) fun w => Reduces n c b w ∧ w &&& a = r ∧ grade c w = grade c r

theorem liftTest_iff (h : Represents c p) (B A : Finset (Fin n)) :
    LiftTest n c (mask B) (mask A) ↔ Unsigned.Lifts p.part p.grade B A := by
  simp only [LiftTest, every_masks, any_masks, mask_inter, mask_eq, h.grade_eq, reduces_iff h]
  rfl

def LawTest (n : ℕ) (c : Code) : Prop :=
  part c 0 ∧ part c (full n) ∧
  (every (List.range n) fun x => part c (2^x)) ∧
  (every (masks n) fun a => every (masks n) fun e =>
    part c a → part c e → part c (a &&& e)) ∧
  (every (masks n) fun b => every (masks n) fun a =>
    part c a → grade c (b &&& a) ≤ grade c b) ∧
  (every (masks n) fun b => every (masks n) fun a => part c a → RowTest n c b a) ∧
  (every (masks n) fun b => every (masks n) fun a =>
    part c a → grade c (b &&& a) = grade c b →
      every (List.range n) fun x => x ∈ equivBitIndices (b &&& a) →
        row c b x = row c (b &&& a) x) ∧
  every (masks n) fun b => every (masks n) fun a => part c a → LiftTest n c b a

theorem lawTest_iff (h : Represents c p) : LawTest n c ↔ Laws p := by
  have e := h.part_eq ∅
  have u := h.part_eq univ
  have s (x : Fin n) := h.part_eq {x}
  rw [mask_empty] at e
  rw [mask_full] at u
  simp only [mask_single] at s
  rw [← AdmissionSearch.lawTest_iff]
  simp only [LawTest, every_range, every_masks, e, u, s, mask_inter, mask_mem, h.part_eq,
    h.grade_eq, h.row_eq, rowTest_iff h, liftTest_iff h]
  rfl

theorem prCut {n b t : α → ℕ} {c : α → Code} (hn : Primrec n) (hc : Primrec c)
    (hb : Primrec b) (ht : Primrec t) : Primrec fun x => cut (n x) (c x) (b x) (t x) :=
  nat_filterBitIndices hb hn (nat_le.comp (ht.comp fst)
    (prRow (hc.comp fst) (hb.comp fst) snd)).primrecRel.decide

set_option maxHeartbeats 1200000

theorem prSub {a : α → ℕ} {b : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => Sub (a x) (b x) := by
  unfold Sub
  with_reducible repeat' first | assumption | block_step

theorem prReduces {n : α → ℕ} {c : α → Code} {b : α → ℕ} {w : α → ℕ}
    (hn : Primrec n) (hc : Primrec c) (hb : Primrec b) (hw : Primrec w) :
    PrimrecPred fun x => Reduces (n x) (c x) (b x) (w x) := by
  unfold Reduces
  with_reducible repeat' first
    | assumption | block_step | apply prSub
    | apply hn.comp | apply hc.comp | apply hb.comp | apply hw.comp

theorem prRowTest {n : α → ℕ} {c : α → Code} {b : α → ℕ} {a : α → ℕ}
    (hn : Primrec n) (hc : Primrec c) (hb : Primrec b) (ha : Primrec a) :
    PrimrecPred fun x => RowTest (n x) (c x) (b x) (a x) := by
  unfold RowTest
  dsimp only
  with_reducible repeat' first
    | assumption | block_step | apply prCut | apply prReduces
    | apply hn.comp | apply hc.comp | apply hb.comp | apply ha.comp

theorem prLiftTest {n : α → ℕ} {c : α → Code} {b : α → ℕ} {a : α → ℕ}
    (hn : Primrec n) (hc : Primrec c) (hb : Primrec b) (ha : Primrec a) :
    PrimrecPred fun x => LiftTest (n x) (c x) (b x) (a x) := by
  unfold LiftTest
  with_reducible repeat' first
    | assumption | block_step | apply prReduces
    | apply hn.comp | apply hc.comp | apply hb.comp | apply ha.comp

theorem primrec_lawTest : PrimrecRel LawTest := by
  change PrimrecPred (fun x : ℕ × Code => LawTest x.1 x.2)
  unfold LawTest
  with_reducible repeat' first | block_step | apply prRowTest | apply prLiftTest

end VCSimpler.FO.Auxiliary.EffectiveBlock
