module

public import VCSimpler.FO.MarkerBlock
public import VCSimpler.FO.OrderMarkers
public import VCSimpler.FO.SignedLimit

/-! # Deletion on an exhaustion containing copies of the signed markers -/

@[expose] public section

namespace VCSimpler.FO.OrderMarkers

open Finset Signed
attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X I : Type} [DecidableEq X] [LinearOrder I]

/-- Finite hypotheses on the output of the successive attachments.
The row condition is restriction to an earlier block at each round.
No cut is assumed to follow the deletion algorithm. -/
structure Exhaustion (X I : Type) [DecidableEq X] [LinearOrder I] where
  list : ℕ → I
  repeats (i : I) (m : ℕ) : ∃ n > m, list n = i
  points : ℕ → Finset X
  exhaustive (x : X) : ∃ N, ∀ n ≥ N, x ∈ points n
  chart (n : ℕ) : Signed.Block (points n)
  legal (n) : (chart n).Legal
  round : X → I
  offset : X → ℕ
  occupied (n) (x : points n) : ∃ m ≤ n, round x = list m
  copy (n) : Fin (n + 2) ↪ points n
  part (n) : (chart n).part (univ.map (copy n))
  mag (n) (a) : (chart n).mag (univ.map (copy n)) (copy n a) =
    (MarkerBlock.block n).mag univ a
  stamp (n) (a) : round (copy n a) = list n
  early (n) : offset (copy n 0) = 1
  lawful (i n) :
    (chart n).tables.Lawful (univ.filter fun x => i ≤ round x)
      (fun x => if round x = i then (offset x : ℕ∞) else ⊤)
  restrict (i : I) {m n} (h : m ≤ n) :
    (chart m).tables.Lawful (univ.filter fun x => i ≤ round x)
      (fun x => if hx : x.val ∈ points n then
        ((chart n).mag (univ.filter fun z => i ≤ round z) ⟨x.val,hx⟩ : ℕ∞) else 0)

namespace Exhaustion

variable (E : Exhaustion X I)

def cut (i : I) : Cut X ℕ where
  carrier := E.points
  chart := E.chart
  mask _ := univ.filter fun x => i ≤ E.round x
  restrict := E.restrict i

def stage (n : ℕ) : Stage E.list E.round n where
  points := E.points n
  tables := (E.chart n).tables
  weak := (E.legal n).weak
  occupied := E.occupied n
  offset x := E.offset x
  lawful := E.lawful (E.list n) n
  marker := univ.map (E.copy n)
  closed := E.part n
  stamped := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact E.stamp n a
  large := MarkerBlock.grade_lower_bound (E.legal n) (E.part n) (E.mag n) (Subset.refl _)
  one := ⟨E.copy n 0, mem_map.mpr ⟨0,mem_univ _,rfl⟩, by simp [E.early]⟩

theorem onto : Function.Surjective E.list := fun i =>
  let ⟨n,_,h⟩ := E.repeats i 0
  ⟨n,h⟩

theorem unbounded (i : I) (m : ℕ) : ∃ n, m < (E.cut i).grade n := by
  obtain ⟨n,he,high,_⟩ := high_at_round E.stage (E.repeats i) m
  subst i
  exact ⟨n,high⟩

/-- The supremum algorithm reads every proposed offset exactly, with
infinity at every later point. -/
theorem read {i : I} {x : X} (hx : i ≤ E.round x) :
    (E.cut i).b x = if E.round x = i then (E.offset x : ℕ∞) else ⊤ := by
  let r := fun z => if E.round z = i then (E.offset z : ℕ∞) else ⊤
  obtain ⟨n,_,e⟩ := E.repeats i 0
  have one : E.round (E.copy n 0) = i := (E.stamp n 0).trans e
  obtain ⟨j,hj⟩ := E.exhaustive x
  have p : (E.cut i).Present n (E.copy n 0) :=
    ⟨E.copy n 0, mem_filter.mpr ⟨mem_univ _,one.ge⟩,rfl⟩
  have q : (E.cut i).Present j x :=
    ⟨⟨x,hj j le_rfl⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  exact ((E.cut i).unique (r := r) (E.lawful i) (E.unbounded i) p
    (by simp [r,one]) q).symm

theorem step (i : I) :
    (∃ x, i ≤ E.round x ∧ (E.cut i).b x = 1) ∧
    {x | i ≤ E.round x ∧ (E.cut i).b x ≠ ⊤} = {x | E.round x = i} := by
  obtain ⟨n,_,e⟩ := E.repeats i 0
  have h := (E.stamp n 0).trans e
  refine ⟨⟨E.copy n 0,h.ge,?_⟩,?_⟩
  · rw [E.read h.ge, ite_eq_left h, E.early, Nat.cast_one]
  · ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx,fin⟩
      by_contra bad
      exact fin ((E.read hx).trans (ite_eq_right bad))
    · intro eq
      exact ⟨eq.ge, by simp [E.read eq.ge,eq]⟩

/-- On the accessible rounds the live points are precisely those not
deleted in a preceding step. After all those steps, every remaining
point has infinite row supremum and the grade bound is infinite. -/
theorem deletion (tail : (wfPart I)ᶜ.Nonempty) :
    (∀ i ∈ wfPart I, (∀ m, ∃ n, m < (E.cut i).grade n) ∧
      (∃ x, i ≤ E.round x ∧ (E.cut i).b x = 1) ∧
      {x | i ≤ E.round x ∧ (E.cut i).b x ≠ ⊤} = {x | E.round x = i}) ∧
    (∀ y, E.round y ∉ wfPart I → (⨆ n, ((E.stage n).entry y : ℕ∞)) = ⊤) ∧
    (⨆ n, ((E.stage n).tables.grade (E.stage n).remainder : ℕ∞)) = ⊤ := by
  refine ⟨fun i _ => ⟨E.unbounded i,E.step i⟩,?_,grade_iSup_eq_top E.stage E.onto tail⟩
  intro y hy
  obtain ⟨N,present⟩ := E.exhaustive y
  exact entry_iSup_eq_top E.stage E.onto hy (N := N) present

end Exhaustion
end VCSimpler.FO.OrderMarkers
