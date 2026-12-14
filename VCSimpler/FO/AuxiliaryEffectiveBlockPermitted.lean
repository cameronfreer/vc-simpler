module

public import VCSimpler.FO.AuxiliaryEffectiveBlockRows
public import VCSimpler.FO.AuxiliaryTheory
public import TauCeti.Computability.Primrec.List

/-! # A uniform test for a complete S3 table on one light set -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveBlock

open UnsignedCode Finset Primrec
open EffectiveDiagram (tuples mem_tuples primrec_tuples)

variable {n m : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

/-- Range over at most n edges, all admissible blocks of this size and
all assignments of vertex sets to edges. -/
def Allowed (n m : ℕ) (q : Matrix) :=
  anyOf (List.range (n+1)) fun k => anyOf (blocks k) fun c =>
    anyOf (tuples (2^m) k) fun l => Fits n m k c l ∧ Matches n m k c l q

theorem primrec_allowed : PrimrecPred (fun x : ℕ × ℕ × Matrix =>
    Allowed x.1 x.2.1 x.2.2) := by
  unfold Allowed
  with_reducible repeat' first
    | block_step | apply prFits | apply prMatches | apply primrec_tuples.comp
    | apply primrec_blocks.comp

theorem allowed_iff [NeZero n] (q : Matrix) :
    Allowed n m q ↔ Permitted admitted (read n m q) := by
  constructor
  · rintro ⟨k,hk,c,hc,l,hl,fit,rel⟩
    obtain ⟨p,hp,adm⟩ := (mem_blocks.mp hc).2
    obtain ⟨s,rfl⟩ := support_tuple.mp hl
    obtain ⟨inj,sz,tr,sz'⟩ := (fits_iff n hp s).mp fit
    exact ⟨k,Nat.le_of_lt_succ (List.mem_range.mp hk),p,adm,s,inj,sz,tr,sz',
      (matches_iff hp s q).mp rel⟩
  · rintro ⟨k,hk,p,adm,s,inj,sz,tr,sz',rel⟩
    obtain ⟨c,hc,hp⟩ := (admissible_iff_mem_blocks p).mp adm
    exact ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),c,hc,_,support_tuple.mpr ⟨s,rfl⟩,
      (fits_iff n hp s).mpr ⟨inj,sz,tr,sz'⟩,(matches_iff hp s q).mpr rel⟩

/-- Enumerate only well-typed queries. The Boolean parameter may read
the answer directly from a finite diagram. -/
abbrev Query := List Code × ℕ × ℕ

def queries (n m : ℕ) : Matrix :=
  (words (tuples m (width n)) n).product ((List.range (n+1)).product (List.range (n+1)))

theorem primrec_queries : Primrec₂ queries := by
  have h := list_range.comp (succ.comp (@fst ℕ ℕ _ _))
  exact (list_product.comp
    (primrec_words.comp (primrec_tuples.comp snd (EffectiveDiagram.primrec_width.comp fst)) fst)
    (list_product.comp h h)).to₂

def collect (n m : ℕ) (test : Query → Bool) := (queries n m).filter test

theorem primrec_collect {n m : α → ℕ} {test : α → Query → Bool} (hn : Primrec n)
    (hm : Primrec m) (ht : Primrec₂ test) :
    Primrec fun x => collect (n x) (m x) (test x) := by
  have h : PrimrecRel (fun q x => test x q = true) :=
    (Primrec.eq.comp (ht.comp snd fst) (const true)).primrecRel
  apply (h.listFilter.comp (primrec_queries.comp hn hm) Primrec.id).of_eq
  intro x
  simp [collect]

theorem read_collect [NeZero n] (test : Query → Bool) (a : Lists n m) (i j : Fin (n+1)) :
    read n m (collect n m test) a i j ↔ test (tupleList a,i.val,j.val) = true := by
  have ht : (tupleList a,i.val,j.val) ∈ queries n m := by
    exact List.mem_product.mpr ⟨mem_words.mpr ⟨a,rfl⟩,
      List.mem_product.mpr ⟨List.mem_range.mpr i.isLt,List.mem_range.mpr j.isLt⟩⟩
  rw [read,Holds,collect,List.mem_filter,and_iff_right ht]

/-- A primitive recursive evaluator of row atoms suffices to check the
whole S3 table, uniformly in the level and the number of vertices. -/
theorem primrec_permitted {n m : α → ℕ} [∀ x, NeZero (n x)]
    {q : ∀ x, Table (n x) (m x)} {test : α → Query → Bool}
    (hn : Primrec n) (hm : Primrec m) (ht : Primrec₂ test)
    (correct : ∀ x a i j, q x a i j ↔ test x (tupleList a,i.val,j.val) = true) :
    PrimrecPred fun x => Permitted admitted (q x) := by
  apply (primrec_allowed.comp (hn.pair (hm.pair (primrec_collect hn hm ht)))).of_eq
  intro x
  have eq : q x = read (n x) (m x) (collect (n x) (m x) (test x)) := by
    funext a i j
    exact propext ((correct x a i j).trans (read_collect _ a i j).symm)
  rw [eq]
  exact allowed_iff _

end VCSimpler.FO.Auxiliary.EffectiveBlock
