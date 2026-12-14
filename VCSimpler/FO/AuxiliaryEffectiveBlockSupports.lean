module

public import VCSimpler.FO.AuxiliaryEffectiveBlockAdmission

/-! # Effective S3 support witnesses on a fixed vertex set -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveBlock

open UnsignedCode Finset Primrec
open EffectiveDiagram (tuples mem_tuples primrec_tuples)

variable {n m : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

variable {k : ℕ} {c l : Code} {p : Data (Fin k)} {s : Fin k → Finset (Fin m)}

def listed {δ : Type} (e : δ → ℕ) (f : Fin k → δ) : Code := List.ofFn (e ∘ f)

theorem listed_at {δ : Type} (e : δ → ℕ) (f : Fin k → δ) (x : Fin k) :
    atPos (listed e f) x.val = e (f x) := by
  rw [atPos, listed, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

theorem tuple_iff {δ : Type} {e : δ → ℕ} {b : ℕ}
    (bound : ∀ x, e x < b) (cover : ∀ i < b, ∃ x, e x = i) :
    l ∈ tuples b k ↔ ∃ f : Fin k → δ, listed e f = l := by
  rw [mem_tuples]
  constructor
  · rintro ⟨len,lt⟩
    have step (i : Fin k) : ∃ x, e x = l[i.val]'(by rw [len]; exact i.isLt) :=
      cover _ (lt _ (List.getElem_mem _))
    choose f hf using step
    refine ⟨f,List.ext_getElem (by simp [listed,len]) ?_⟩
    intro i hi hj
    simp only [listed,List.getElem_ofFn]
    exact hf ⟨i,by omega⟩
  · rintro ⟨f,rfl⟩
    refine ⟨List.length_ofFn,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hi
    exact bound _

theorem support_tuple : l ∈ tuples (2^m) k ↔ ∃ s : Fin k → Finset (Fin m), listed mask s = l :=
  tuple_iff mask_lt fun _ => mask_surj

theorem fin_tuple : l ∈ tuples m k ↔ ∃ f : Fin k → Fin m, listed Fin.val f = l :=
  tuple_iff Fin.isLt fun i h => ⟨⟨i,h⟩,rfl⟩

def combined (l : Code) (a : ℕ) :=
  equivBitIndices.symm (a.bitIndices.flatMap fun i => (atPos l i).bitIndices).toFinset

theorem combined_mask (s : Fin k → Finset (Fin m)) (A : Finset (Fin k)) :
    combined (listed mask s) (mask A) = mask (A.biUnion s) := by
  unfold combined
  apply equivBitIndices.injective
  rw [Equiv.apply_symm_apply, show equivBitIndices (mask (A.biUnion s)) = _ from
    equivBitIndices.apply_symm_apply ((A.biUnion s).map (valEmb m))]
  ext x
  rw [List.mem_toFinset,List.mem_flatMap]
  simp only [← List.mem_toFinset]
  change (∃ i ∈ equivBitIndices (mask A), x ∈ equivBitIndices (atPos (listed mask s) i)) ↔ _
  rw [mask, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change x ∈ equivBitIndices (atPos (listed mask s) j.val) at hx
    rw [listed_at,mask,Equiv.apply_symm_apply] at hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨y,mem_biUnion.mpr ⟨j,hj,hy⟩,rfl⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    refine ⟨j.val,mem_map.mpr ⟨j,hj,rfl⟩,?_⟩
    rw [listed_at,mask,Equiv.apply_symm_apply]
    exact mem_map.mpr ⟨y,hy,rfl⟩

def Fits (n m k : ℕ) (c l : Code) : Prop :=
  (every (List.range k) fun x => every (List.range k) fun y =>
    atPos l x = atPos l y → x = y) ∧
  (every (List.range k) fun x => size (atPos l x) = width n) ∧
  (every (masks k) fun a => part c a ↔ anyOf (masks m) fun u =>
    every (List.range k) fun x => Sub (atPos l x) u ↔ x ∈ equivBitIndices a) ∧
  every (masks k) fun a => part c a → size (combined l a) =
    Nat.factorial (n+1) - Nat.factorial (n+1-size a)

theorem fits_iff (n : ℕ) (hp : Represents c p) (s : Fin k → Finset (Fin m)) :
    Fits n m k c (listed mask s) ↔
      Function.Injective s ∧ (∀ x, (s x).card = width n) ∧
      (∀ A, p.part A ↔ ∃ U, Supports.trace s univ U = A) ∧
      (∀ A, p.part A → (A.biUnion s).card =
        Nat.factorial (n+1) - Nat.factorial (n+1-A.card)) := by
  have tr (U : Finset (Fin m)) (A) :
      Supports.trace s univ U = A ↔ ∀ x, s x ⊆ U ↔ x ∈ A := by
    simp only [Finset.ext_iff, Supports.trace, mem_filter, mem_univ, true_and]
  simp only [Fits, every_range, every_masks, any_masks, listed_at, mask_eq, Fin.val_inj,
    size_mask, sub_mask, mask_mem, hp.part_eq, combined_mask, tr]
  rfl

theorem prCombined {l : α → Code} {a : α → ℕ} (hl : Primrec l) (ha : Primrec a) :
    Primrec fun x => combined (l x) (a x) :=
  equivBitIndices_symm_toFinset.comp (list_flatMap (nat_bitIndices.comp ha)
    (nat_bitIndices.comp (prAtPos (hl.comp fst) snd)).to₂)

set_option maxHeartbeats 1600000 in
theorem prFits {n m k : α → ℕ} {c l : α → Code}
    (hn : Primrec n) (hm : Primrec m) (hk : Primrec k) (hc : Primrec c) (hl : Primrec l) :
    PrimrecPred fun x => Fits (n x) (m x) (k x) (c x) (l x) := by
  unfold Fits width
  with_reducible repeat' first
    | assumption | block_step | apply prSub | apply prAtPos | apply prCombined
    | apply EffectiveDiagram.primrec_width.comp | apply EffectiveDiagram.primrec_factorial.comp
    | apply nat_sub.comp | apply hn.comp | apply hm.comp | apply hk.comp | apply hc.comp
    | apply hl.comp

end VCSimpler.FO.Auxiliary.EffectiveBlock
