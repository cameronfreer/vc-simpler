module

public import VCSimpler.FO.AuxiliaryEffectiveBlockSupports

/-! # Testing the exact row relation on all lists of vertices -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveBlock

open UnsignedCode Finset Primrec
open EffectiveDiagram (tuples mem_tuples primrec_tuples)

variable {n m : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

variable {k : ℕ}

def words (l : List Code) : ℕ → List (List Code)
  | 0 => [[]]
  | k+1 => (words l k).flatMap fun r => l.map fun x => x :: r

theorem primrec_words : Primrec₂ words := by
  let g := fun (l : List Code) (p : ℕ × List (List Code)) =>
    p.2.flatMap fun r => l.map fun x => x :: r
  have hg : Primrec₂ g := by
    unfold g
    exact to₂ (list_flatMap (snd.comp snd) (to₂
      (list_map (fst.comp fst) (to₂ (list_cons.comp snd (snd.comp fst))))))
  apply (nat_rec (const [[]]) hg).of_eq
  intro l k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun r => g l (k,r)) ih

def tupleList {w : ℕ} (a : Fin n → Fin w → Fin m) := List.ofFn fun i => listed Fin.val (a i)

theorem mem_words {w : ℕ} {l : List Code} :
    l ∈ words (tuples m w) n ↔ ∃ a : Fin n → Fin w → Fin m, tupleList a = l := by
  induction n generalizing l with
  | zero =>
    simp only [words, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, by simp [tupleList]⟩
    · rintro ⟨a,rfl⟩
      simp [tupleList]
  | succ n ih =>
    rw [words,List.mem_flatMap]
    constructor
    · rintro ⟨r,hr,hl⟩
      obtain ⟨a,rfl⟩ := ih.mp hr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
      obtain ⟨b,rfl⟩ := fin_tuple.mp hx
      exact ⟨Fin.cons b a, by simp [tupleList,List.ofFn_succ]⟩
    · rintro ⟨a,rfl⟩
      refine ⟨_,ih.mpr ⟨fun i => a i.succ,rfl⟩,List.mem_map.mpr
        ⟨_,fin_tuple.mpr ⟨a 0,rfl⟩,?_⟩⟩
      simp [tupleList,List.ofFn_succ]

def bits (l : Code) := equivBitIndices.symm l.toFinset

theorem bits_listed (f : Fin n → Fin m) :
    bits (listed Fin.val f) = mask (univ.image f) := by
  unfold bits mask
  congr 1
  ext i
  simp [listed, List.mem_ofFn, valEmb]

abbrev Matrix := List (List Code × ℕ × ℕ)

def Holds (q : Matrix) (a : List Code) (i j : ℕ) := (a,i,j) ∈ q

def valueTest (n k : ℕ) (c l : Code) (a : List Code) (i j : ℕ) :=
  anyOf (tuples k n) fun b =>
    (every (List.range n) fun r => bits (a.getD r []) = atPos l (atPos b r)) ∧
    i = grade c (bits b) ∧ j = row c (bits b) (atPos b 0)

def Matches (n m k : ℕ) (c l : Code) (q : Matrix) :=
  every (words (tuples m (width n)) n) fun a =>
    every (List.range (n+1)) fun i => every (List.range (n+1)) fun j =>
      Holds q a i j ↔ valueTest n k c l a i j

theorem prHolds {q : α → Matrix} {a : α → List Code} {i j : α → ℕ}
    (hq : Primrec q) (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    PrimrecPred fun x => Holds (q x) (a x) (i x) (j x) := by
  apply (Primrec.eq.exists_mem_list.comp hq (ha.pair (hi.pair hj))).of_eq
  intro x
  simp [Holds]

theorem prBits {l : α → Code} (hl : Primrec l) : Primrec fun x => bits (l x) :=
  equivBitIndices_symm_toFinset.comp hl

set_option maxHeartbeats 1800000 in
theorem prMatches {n m k : α → ℕ} {c l : α → Code} {q : α → Matrix}
    (hn : Primrec n) (hm : Primrec m) (hk : Primrec k) (hc : Primrec c) (hl : Primrec l)
    (hq : Primrec q) : PrimrecPred fun x => Matches (n x) (m x) (k x) (c x) (l x) (q x) := by
  unfold Matches valueTest width
  with_reducible repeat' first
    | assumption | block_step | apply prAtPos | apply prBits | apply prHolds
    | apply primrec_words.comp | apply primrec_tuples.comp | apply EffectiveDiagram.primrec_width.comp
    | apply (list_getD []).comp | apply hn.comp | apply hk.comp
    | apply hc.comp | apply hl.comp | apply hq.comp

theorem any_fin_tuple (n k : ℕ) (P : Code → Prop) :
    anyOf (tuples k n) P ↔ ∃ b : Fin n → Fin k, P (listed Fin.val b) := by
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨b,rfl⟩ := fin_tuple.mp hl
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨_,fin_tuple.mpr ⟨b,rfl⟩,h⟩

variable [NeZero n] {c : Code} {p : Data (Fin k)}

def read (n m : ℕ) [NeZero n] (q : Matrix) : Table n m :=
  fun a i j => Holds q (tupleList a) i.val j.val

theorem valueTest_iff (hp : Represents c p) (s : Fin k → Finset (Fin m))
    (a : Lists n m) (i j : ℕ) :
    valueTest n k c (listed mask s) (tupleList a) i j ↔
    ∃ b : Fin n → Fin k, (∀ r, univ.image (a r) = s (b r)) ∧
      i = p.grade (TableCode.mask b) ∧ j = p.row (TableCode.mask b) (b 0) := by
  have get (r : Fin n) : (tupleList a).getD r.val [] = listed Fin.val (a r) := by
    rw [tupleList,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  have first (b : Fin n → Fin k) : atPos (listed Fin.val b) 0 = (b 0).val :=
    listed_at Fin.val b 0
  simp only [valueTest, any_fin_tuple, every_range]
  simp only [get, bits_listed, listed_at, first, mask_eq, hp.grade_eq, hp.row_eq,TableCode.mask]

theorem matches_iff (hp : Represents c p) (s : Fin k → Finset (Fin m)) (q : Matrix) :
    Matches n m k c (listed mask s) q ↔
      ∀ a i j, read n m q a i j ↔ ∃ b : Fin n → Fin k,
        (∀ r, univ.image (a r) = s (b r)) ∧ i.val = p.grade (TableCode.mask b) ∧
        j.val = p.row (TableCode.mask b) (b 0) := by
  simp only [Matches,every_range]
  constructor
  · intro h a i j
    exact (h _ (mem_words.mpr ⟨a,rfl⟩) i j).trans (valueTest_iff hp s a _ _)
  · intro h l hl i j
    obtain ⟨a,rfl⟩ := mem_words.mp hl
    exact (h a i j).trans (valueTest_iff hp s a _ _).symm

end VCSimpler.FO.Auxiliary.EffectiveBlock
