module

public import VCSimpler.Arrows
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-! # The ordinal of removal is visible in the directed graph

Survival through an ordinal is expressed without any grades, stamps or bounds.
A complete block of source deletions recovers the next top. Inside the block
the round of disappearance, together with the singleton grade, recovers the stamp.
-/

@[expose] public section

namespace VCSimpler.Reading

open Ordinal Order Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {x : M} {d : ℕ}

/-- Survival just before round α. At limits the witnesses may vary with β. -/
def Survives (α : Ordinal.{0}) (x : M) : Prop :=
  ∀ β < α, ∃ y, Arrow y x ∧ Survives β y
termination_by α

theorem Survives.mono {α β : Ordinal.{0}} (h : Survives α x) (le : β ≤ α) :
    Survives β x := by
  rw [Survives] at h ⊢
  exact fun γ lt => h γ (lt.trans_le le)

theorem survives_succ (α : Ordinal.{0}) (x : M) :
    Survives (succ α) x ↔ Survives α x ∧ ∃ y, Arrow y x ∧ Survives α y := by
  constructor
  · intro h
    refine ⟨h.mono (le_succ _),?_⟩
    rw [Survives] at h
    exact h α (lt_succ _)
  · rintro ⟨_,y,a,h⟩
    rw [Survives]
    exact fun β lt => ⟨y,a,h.mono (lt_succ_iff.mp lt)⟩

theorem survives_add (α : Ordinal.{0}) (i : ℕ) (x : M) :
    Survives (α + i) x ↔ Rounds (Survives α) i x := by
  induction i generalizing x with
  | zero => simp [Rounds]
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc,← succ_eq_add_one,survives_succ]
    simp only [Rounds,ih]

/-- The finite rounds in the earlier blocks are cofinal. -/
theorem survives_blocks (ξ : Ordinal.{0}) (x : M) :
    Survives (ω * ξ) x ↔ ∀ β < ξ, ∀ i : ℕ, Survives (ω * β + i) x := by
  constructor
  · intro h β lt i
    apply h.mono
    have le : ω * succ β ≤ ω * ξ := by have := succ_le_of_lt lt; gcongr
    rw [Ordinal.mul_succ] at le
    exact le_trans (by have := (natCast_lt_omega0 i).le; gcongr) le
  · intro h
    rw [Survives]
    intro α lt
    have small := (lt_mul_iff_div_lt omega0_ne_zero).mp lt
    have bound := lt_mul_succ_div α omega0_ne_zero
    rw [Ordinal.mul_succ] at bound
    obtain ⟨j,hj,hα⟩ := (lt_add_iff_of_isSuccLimit isSuccLimit_omega0).mp bound
    obtain ⟨i,rfl⟩ := lt_omega0.mp hj
    have hi := h _ small i
    rw [Survives] at hi
    exact hi α hα

theorem survives_top (r : Receiver ξ l) (x : M) :
    Survives (ω * ξ) x ↔ l x = none := by
  induction ξ using WellFoundedLT.induction generalizing l x with
  | ind ξ ih =>
    rw [survives_blocks]
    have block (β : Ordinal.{0}) (lt : β < ξ) :
        (∀ i : ℕ, Survives (ω * β + i) x) ↔ (l x).project (succ β) = none := by
      have earlier := receiver_project r lt.le
      have eq : Survives (M := M) (ω * β) = fun z => (l z).project β = none :=
        funext fun z => propext (ih β lt earlier z)
      simp only [survives_add,eq]
      exact prune_successor (receiver_project r (succ_le_of_lt lt))
        (fun z => Stamp.project_project (le_succ β) (l z)) x
    constructor
    · intro h
      have vis := r.1.visible x
      rcases e : l x with _ | ⟨β,n⟩
      · rfl
      rw [e] at vis
      have vis := (Stamp.project_eq_some.mp vis).1
      have bad := (block β vis).mp (h β vis)
      simp [e,Stamp.project] at bad
    · intro h β lt
      apply (block β lt).mpr
      rw [h]
      rfl

theorem survives_round (r : Receiver ξ l) (hx : l x = none) (g : Grade x d) (i : ℕ) :
    Survives (ω * ξ + i) x ↔ ↑(d+i) ≤ limiting ξ l x := by
  have eq : Survives (M := M) (ω * ξ) = fun z => l z = none :=
    funext fun z => propext (survives_top r z)
  rw [survives_add,eq,rounds_iff r hx g]

def ErasedAt (α : Ordinal.{0}) (x : M) : Prop :=
  Survives α x ∧ ¬ Survives (succ α) x

/-- Inside an advancing block, a vertex of grade d disappears in
round i exactly when its departure offset is d+i. -/
theorem erased_iff_stamp (v : Receiver (succ ξ) l) (g : Grade x d) (i : ℕ) :
    ErasedAt (ω * ξ + i) x ↔ ∃ n : ℕ+, l x = some (ξ,n) ∧ n.val = d+i := by
  let p := fun z => (l z).project ξ
  have r : Receiver ξ p := receiver_project v (le_succ _)
  by_cases hx : p x = none
  · have he := successor_offset v (l := p) (fun _ => rfl) hx
    have e : succ (ω * ξ + ↑i) = ω * ξ + ↑(i+1 : ℕ) := by
      rw [succ_eq_add_one,Nat.cast_succ,add_assoc]
    rw [ErasedAt,e,survives_round r hx g,survives_round r hx g,← he]
    rcases Stamp.offset_at_successor (v.1.visible x)
        (Stamp.project_eq_none.mp hx) with h | ⟨n,h⟩
    · simp [h,Stamp.offset]
    · simp only [h,Stamp.offset,↓reduceIte,ENat.natCast_le_natCast,Option.some.injEq,
        Prod.mk.injEq,true_and,exists_eq_left']
      omega
  · constructor
    · exact fun h => (hx ((survives_top r x).mp (h.1.mono le_self_add))).elim
    · rintro ⟨n,e,_⟩
      exact (hx (by simp [p,e,Stamp.project])).elim

theorem read_stamp {β : Ordinal.{0}} (r : Receiver ξ l) (lt : β < ξ)
    (g : Grade x d) (i : ℕ) :
    ErasedAt (ω * β + i) x ↔ ∃ n : ℕ+, l x = some (β,n) ∧ n.val = d+i := by
  rw [erased_iff_stamp (receiver_project r (succ_le_of_lt lt)) g]
  simp [Stamp.project_eq_some]

end VCSimpler.Reading
