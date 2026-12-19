module

public import VCSimpler.FO.FaceBoundaryCover
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Prescribing the size of every face in advance

With r generators, at most 2^r proper faces contribute to the boundary.
Use the same bound on the number of requests for every boundary of
that size, regardless of its labels or the generator order.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds Completion
open FaceCompletion
open scoped Classical
noncomputable section

def faceSize : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | r+2 =>
    let m := faceSize (r+1)
    let N := 2^(r+2) * m
    max (m+1) (budget N N)

theorem faceSize_mono : StrictMono faceSize := by
  apply strictMono_nat_of_lt_succ
  rintro (_|r)
  · simp [faceSize]
  · conv_rhs => rw [faceSize]
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

def boundaryBound (r : ℕ) := 2^r * faceSize (r-1)

theorem enough {r : ℕ} (hr : 1 < r) :
    budget (boundaryBound r) (boundaryBound r) ≤ faceSize r := by
  obtain _|_|r := r
  · omega
  · omega
  conv_rhs => rw [faceSize]
  exact le_max_right _ _

variable {G X J : Type} [DecidableEq G] [DecidableEq X] {s : Finset G}

theorem boundary_le (face : Finset G → Finset X)
    (pad : ∀ t ⊂ s, (face t).card = faceSize t.card) :
    (s.ssubsets.biUnion face).card ≤ boundaryBound s.card := by
  have count : s.ssubsets.card ≤ 2^s.card := by
    rw [← card_powerset]
    exact card_le_card (fun t ht => mem_powerset.mpr (mem_ssubsets.mp ht).1)
  refine le_trans (card_biUnion_le_card_mul _ _ (faceSize (s.card-1)) ?_)
    (Nat.mul_le_mul_right _ count)
  intro t ht
  have lt := mem_ssubsets.mp ht
  rw [pad t lt]
  exact faceSize_mono.monotone (Nat.le_sub_one_of_lt (card_lt_card lt))

variable [LinearOrder J] {n : ℕ} {T : Diagram ℕ X}
  {I : Finset ℕ} {f : Fin n ↪ X} {l : Fin n → Mark J}

/-- Each call to completion can be made independently. The size is fixed
by the number of generators, and the earlier grades and departure
rounds are preserved. -/
theorem Cover.finish_size [Infinite X] (d : Cover T I f l) (large : 1 < n)
    (hr : 1 < s.card) (face : Finset G → Finset X)
    (pad : ∀ t ⊂ s, (face t).card = faceSize t.card)
    (cover : T.carrier I = s.ssubsets.biUnion face) :
    ∃ Q, ∃ k : Keep d.pieces.stage Q, ∃ g : Fin Q.n ↪ X, ∃ U : Diagram ℕ X, ∃ H,
      ∃ c : Layout Q g U H, Q.n = faceSize s.card ∧ Built k ∧ Growth d.layout c k ∧
        Admissible c.block ∧ Labelled c.block Q.l ∧
        (∀ i, c.block.grade (mask Q.l i) = T.grade I ((mask l i).map f)) ∧
        (last l = ∅ → last Q.l = ∅) := by
  have le : n ≤ boundaryBound s.card := by
    have h := boundary_le face pad
    rwa [← cover,← d.points,card_map,card_univ,Fintype.card_fin] at h
  obtain ⟨Q,k,hist,adm,sz⟩ := pad_bounded d.pieces.stage large
    ⟨0,Nat.zero_lt_of_lt large⟩ le (enough hr)
  obtain ⟨g,eq⟩ := extend_coordinates k f
  obtain ⟨U,H,c,grow⟩ := hist.realize d.layout eq
  refine ⟨Q,k,g,U,H,c,sz,hist,grow,c.admissible adm,c.labelled,?_,hist.departs⟩
  intro i
  exact (grow.grades i).trans (d.pieces.agree.grade ((mask l i).map f)).symm

end
end VCSimpler.FO.Unsigned.FaceBoundary
