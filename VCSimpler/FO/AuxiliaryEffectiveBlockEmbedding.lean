module

public import VCSimpler.FO.AuxiliaryEffectiveBlockLaws

/-! # Finding embeddings between coded unsigned blocks -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveBlock

open UnsignedCode Finset Primrec
open EffectiveDiagram (tuples mem_tuples primrec_tuples)

variable {n m : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

variable {c d : Code} {p : Data (Fin m)} {q : Data (Fin n)} {l : List ℕ}

def atPos (l : List ℕ) (i : ℕ) := l.getD i 0

def push (l : List ℕ) (b : ℕ) :=
  equivBitIndices.symm ((equivBitIndices b).image (atPos l))

def Tracks (l : List ℕ) (e : Fin m ↪ Fin n) : Prop :=
  ∀ x : Fin m, atPos l x.val = (e x).val

theorem Tracks.push_mask {e : Fin m ↪ Fin n} (h : Tracks l e) (B : Finset (Fin m)) :
    push l (mask B) = mask (B.map e) := by
  rw [push, mask, Equiv.apply_symm_apply, mask, map_map, map_eq_image, image_image, map_eq_image]
  exact congrArg equivBitIndices.symm (image_congr fun x _ => h x)

theorem Tracks.push_full {e : Fin m ↪ Fin n} (h : Tracks l e) :
    push l (full m) = mask (univ.map e) := by
  rw [← mask_full, h.push_mask]

def EmbTest (m : ℕ) (c d : Code) (l : List ℕ) : Prop :=
  (every (List.range m) fun x => every (List.range m) fun y =>
    atPos l x = atPos l y → x = y) ∧
  part d (push l (full m)) ∧
  (every (masks m) fun b => part c b ↔ part d (push l b)) ∧
  (every (masks m) fun b => grade d (push l b) = grade c b) ∧
  every (masks m) fun b => every (List.range m) fun x =>
    row d (push l b) (atPos l x) = row c b x

theorem embTest_iff (hc : Represents c p) (hd : Represents d q)
    (hl : l ∈ tuples n m) :
    EmbTest m c d l ↔ ∃ e : Embedding p q, Tracks l e.toEmbedding := by
  simp only [EmbTest, every_range, every_masks]
  constructor
  · rintro ⟨inj, rest⟩
    obtain ⟨len,bnd⟩ := mem_tuples.mp hl
    have lt (x : Fin m) : atPos l x.val < n := by
      rw [atPos, List.getD_eq_getElem _ _ (len.symm ▸ x.isLt)]
      exact bnd _ (List.getElem_mem _)
    let e : Fin m ↪ Fin n :=
      ⟨fun x => ⟨_,lt x⟩, fun x y h => Fin.ext (inj x y (congrArg Fin.val h))⟩
    have ht : Tracks l e := fun _ => rfl
    simp only [ht.push_full, ht.push_mask, hc.part_eq, hd.part_eq, hc.grade_eq, hd.grade_eq,
      show ∀ x : Fin m, atPos l x.val = (e x).val from ht, hd.row_eq, hc.row_eq] at rest
    exact ⟨⟨e,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2⟩,ht⟩
  · rintro ⟨e,ht⟩
    simp only [ht.push_full, ht.push_mask, hc.part_eq, hd.part_eq, hc.grade_eq, hd.grade_eq,
      show ∀ x : Fin m, atPos l x.val = (e.toEmbedding x).val from ht, hd.row_eq, hc.row_eq]
    exact ⟨fun _ _ h => congrArg Fin.val (e.toEmbedding.injective (Fin.ext h)),
      e.image_part,e.part,e.grade,e.row⟩

theorem exists_tracks (e : Fin m ↪ Fin n) : ∃ l ∈ tuples n m, Tracks l e := by
  refine ⟨List.ofFn fun i => (e i).val, mem_tuples.mpr ⟨List.length_ofFn,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,rfl⟩ := (List.mem_ofFn' _ _).mp hi
    exact (e x).isLt
  · intro i
    rw [atPos, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

def allEmb (m n : ℕ) (c d : Code) (P : List ℕ → Prop) : Prop :=
  every (tuples n m) fun l => EmbTest m c d l → P l

def someEmb (m n : ℕ) (c d : Code) (P : List ℕ → Prop) : Prop :=
  anyOf (tuples n m) fun l => EmbTest m c d l ∧ P l

theorem allEmb_iff (hc : Represents c p) (hd : Represents d q)
    {P : List ℕ → Prop} {Q : Embedding p q → Prop}
    (h : ∀ l (e : Embedding p q), Tracks l e.toEmbedding → (P l ↔ Q e)) :
    allEmb m n c d P ↔ ∀ e, Q e := by
  constructor
  · intro test e
    obtain ⟨l,hl,he⟩ := exists_tracks e.toEmbedding
    exact (h l e he).mp (test l hl ((embTest_iff hc hd hl).mpr ⟨e,he⟩))
  · intro test l hl hE
    obtain ⟨e,he⟩ := (embTest_iff hc hd hl).mp hE
    exact (h l e he).mpr (test e)

theorem someEmb_iff (hc : Represents c p) (hd : Represents d q)
    {P : List ℕ → Prop} {Q : Embedding p q → Prop}
    (h : ∀ l (e : Embedding p q), Tracks l e.toEmbedding → (P l ↔ Q e)) :
    someEmb m n c d P ↔ ∃ e, Q e := by
  constructor
  · rintro ⟨l,hl,hE,hp⟩
    obtain ⟨e,he⟩ := (embTest_iff hc hd hl).mp hE
    exact ⟨e,(h l e he).mp hp⟩
  · rintro ⟨e,hq⟩
    obtain ⟨l,hl,he⟩ := exists_tracks e.toEmbedding
    exact ⟨l,hl,(embTest_iff hc hd hl).mpr ⟨e,he⟩,(h l e he).mpr hq⟩

theorem prAtPos {l : α → List ℕ} {i : α → ℕ} (hl : Primrec l) (hi : Primrec i) :
    Primrec fun x => atPos (l x) (i x) :=
  (list_getD 0).comp hl hi

theorem prPush {l : α → List ℕ} {i : α → ℕ} (hl : Primrec l) (hi : Primrec i) :
    Primrec fun x => push (l x) (i x) :=
  equivBitIndices_symm_image (prAtPos (hl.comp fst) snd).to₂ hi

set_option maxHeartbeats 1400000 in
theorem prEmbTest {m : α → ℕ} {c : α → Code} {d : α → Code} {l : α → Code}
    (hm : Primrec m) (hc : Primrec c) (hd : Primrec d) (hl : Primrec l) :
    PrimrecPred fun x => EmbTest (m x) (c x) (d x) (l x) := by
  unfold EmbTest
  with_reducible repeat' first
    | assumption | block_step | apply prPush | apply prAtPos
    | apply hm.comp | apply hc.comp | apply hd.comp | apply hl.comp

theorem prAllEmb {m n : α → ℕ} {c d : α → Code} {P : α → List ℕ → Prop}
    (hm : Primrec m) (hn : Primrec n) (hc : Primrec c) (hd : Primrec d)
    (hp : PrimrecPred fun x : List ℕ × α => P x.2 x.1) :
    PrimrecPred fun x => allEmb (m x) (n x) (c x) (d x) (P x) :=
  prEvery (primrec_tuples.comp hn hm) (prImp
    (prEmbTest (hm.comp snd) (hc.comp snd) (hd.comp snd) fst) hp)

theorem prSomeEmb {m n : α → ℕ} {c d : α → Code} {P : α → List ℕ → Prop}
    (hm : Primrec m) (hn : Primrec n) (hc : Primrec c) (hd : Primrec d)
    (hp : PrimrecPred fun x : List ℕ × α => P x.2 x.1) :
    PrimrecPred fun x => someEmb (m x) (n x) (c x) (d x) (P x) :=
  prAny (primrec_tuples.comp hn hm) (PrimrecPred.and
    (prEmbTest (hm.comp snd) (hc.comp snd) (hd.comp snd) fst) hp)

end VCSimpler.FO.Auxiliary.EffectiveBlock
