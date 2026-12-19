module

public import VCSimpler.FO.FacePool
public import Mathlib.SetTheory.Cardinal.Continuum

/-! # Separating generators at sufficiently late hypergraph levels

The complexity of the finite scheme for each prefix length can grow
arbitrarily fast. Use the longest affordable prefix (and start at the
first level with a representation of the empty prefix). The first
separating level of two tags gives their common weight until they split.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Cardinal Finset
open scoped Classical

theorem binary_codes {X : Type} (bound : #X ≤ 𝔠) : Nonempty (X ↪ (ℕ → Fin 2)) := by
  change #X ≤ #(ℕ → Fin 2)
  rw [mk_arrow,lift_id,lift_id,mk_fin,mk_nat]
  simpa using bound

namespace Prefix

variable (cost : ℕ → ℕ)

/-- Lengths available at level n. The cutoff at n makes the maximum finite. -/
def choices (n : ℕ) := (range (n+1)).filter (fun j => cost j ≤ n)

def depth (n : ℕ) := (choices cost n).sup id

theorem mono : Monotone (depth cost) := by
  intro n m le
  apply sup_mono
  intro i hi
  simp only [choices,mem_filter,mem_range] at hi ⊢
  omega

theorem affordable {n} (hn : cost 0 ≤ n) : cost (depth cost n) ≤ n := by
  have ne : (choices cost n).Nonempty := ⟨0,by simp [choices,hn]⟩
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup (choices cost n) ne id
  unfold depth
  rw [e]
  exact (mem_filter.mp hi).2

theorem deep {i n} (h : max i (cost i) ≤ n) : i ≤ depth cost n :=
  le_sup (f := id) (show i ∈ choices cost n by simp [choices]; omega)

variable {X : Type} (e : X ↪ (ℕ → Fin 2)) {x y : X}

def code (n : ℕ) (x : X) (k : Fin (depth cost n)) := e x k.val

theorem coarsen {i j : ℕ} (le : i ≤ j) (h : code cost e j x = code cost e j y) :
    code cost e i x = code cost e i y :=
  funext fun k => congrFun h ⟨k.val,k.isLt.trans_le (mono cost le)⟩

theorem separated (ne : x ≠ y) : ∃ n, code cost e n x ≠ code cost e n y := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp (e.injective.ne ne)
  let n := max (i+1) (cost (i+1))
  exact ⟨n,fun eq => h (congrFun eq ⟨i,deep cost (i := i+1) le_rfl⟩)⟩

/-- First separating level. A value of zero also serves as the light weight. -/
noncomputable def splitAt (x y : X) : ℕ :=
  if ne : x ≠ y then Nat.find (separated cost e ne) else 0

theorem separate_iff (ne : x ≠ y) (n : ℕ) :
    code cost e n x ≠ code cost e n y ↔ splitAt cost e x y ≤ n := by
  rw [splitAt,dite_eq_left ne]
  exact ⟨Nat.find_min' (separated cost e ne),fun le h => Nat.find_spec (separated cost e ne) (coarsen cost e le h)⟩

theorem splitAt_comm (x y : X) : splitAt cost e x y = splitAt cost e y x := by
  by_cases ne : x = y
  · rw [ne]
  apply le_antisymm
  · exact (separate_iff cost e ne _).mp (Ne.symm ((separate_iff cost e (Ne.symm ne) _).mpr le_rfl))
  exact (separate_iff cost e (Ne.symm ne) _).mp (Ne.symm ((separate_iff cost e ne _).mpr le_rfl))

noncomputable def weight (n : ℕ) (x y : X) : ℕ :=
  if n < splitAt cost e x y then splitAt cost e x y else 0

theorem light_iff (n : ℕ) :
    weight cost e n x y = 0 ↔ x = y ∨ code cost e n x ≠ code cost e n y := by
  by_cases ne : x = y
  · simp [weight,splitAt,ne]
  rw [or_iff_right ne,separate_iff cost e ne]
  simp only [weight]
  split <;> omega

theorem heavy {n : ℕ} (h : weight cost e n x y ≠ 0) :
    n < weight cost e n x y := by
  unfold weight at *
  split <;> simp_all

theorem weight_anti (x y : X) : Antitone (fun n => weight cost e n x y) := by
  intro n m le
  change weight cost e m x y ≤ weight cost e n x y
  unfold weight
  split <;> split <;> omega

theorem eventually_injective (F : Finset X) :
    ∃ N, ∀ n ≥ N, cost (depth cost n) ≤ n ∧ Set.InjOn (code cost e n) (↑F) := by
  let b := fun x => F.sup (splitAt cost e x)
  refine ⟨max (cost 0) (F.sup b),fun n le => ⟨affordable cost (le_max_left _ _ |>.trans le),?_⟩⟩
  intro x hx y hy eq
  by_contra ne
  exact (separate_iff cost e ne n).mpr ((le_sup (f := splitAt cost e x) hy).trans
    ((le_sup (f := b) hx).trans ((le_max_right _ _).trans le))) eq

end Prefix
end VCSimpler.FO.FacePool
