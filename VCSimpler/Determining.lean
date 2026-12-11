module

public import VCSimpler.TerminalMatch

/-! # Determining roots and their terminal isomorphism types -/

@[expose] public section

namespace VCSimpler.Reading

open Coding FirstOrder

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N] {ξ : Ordinal.{0}}

noncomputable def indices {n} (xs : Fin n → M) (seed : Set M) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => xs i ∈ seed)

omit [chartLanguage.Structure M] in
@[simp] theorem mem_indices {n} {xs : Fin n → M} {seed : Set M} {i} :
    i ∈ indices xs seed ↔ xs i ∈ seed := by classical simp [indices]

def Determines (l : M → Stamp) (seed : Set M) (ξ : Ordinal.{0}) :=
  ∀ n (D : Chart (Fin n) ξ) (xs : Fin n → M), Occurs l D xs → seed ⊆ Set.range xs →
    D.tables.MinimalOver (finalTop D.label) (indices xs seed)

def minimalClass (ξ : Ordinal.{0}) : RequestClass ξ := fun n _ k D =>
  D.tables.MinimalOver (finalTop D.label) (Finset.univ.image (Fin.castAdd (n := n) k))

theorem exact_above_determining {l : M → Stamp} (h : Receiver ξ l) {seed} (det : Determines l seed ξ) :
    ExactAbove l seed (minimalClass ξ) := by
  intro n A xs root incl k D fits labels
  constructor
  · rintro ⟨ys,copy⟩
    let zs := Fin.append xs ys
    have inside : seed ⊆ Set.range zs := by
      intro x hx; obtain ⟨i,rfl⟩ := incl hx; exact ⟨Fin.castAdd k i,by simp [zs]⟩
    have hm := det _ D zs copy inside
    have inj := (diagram_of_names h.1 copy.1).1
    have sub : indices zs seed ⊆ Finset.univ.image (Fin.castAdd (n := n) k) := by
      intro i hi
      obtain ⟨j,hj⟩ := incl (mem_indices.mp hi)
      have he : zs (Fin.castAdd k j) = zs i := by simpa [zs] using hj
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,inj he⟩
    intro W hw eq
    apply hm W hw
    simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr sub] using
      congrArg (· ∩ indices zs seed) eq
  · intro min
    exact h.2 _ A.base _ D fits min xs root.1 (fun i => (root.2 i).trans (labels i))

theorem iso_of_determining [Countable M] [Countable N] {l : M → Stamp} {k : N → Stamp}
    (u : Receiver ξ l) (v : Receiver ξ k) {n} (C : Chart (Fin n) ξ) (xs : Fin n → M) (ys : Fin n → N)
    (src : Occurs l C xs) (dst : Occurs k C ys) (hm : Determines l (Set.range xs) ξ)
    (hn : Determines k (Set.range ys) ξ) : Nonempty (M ≃[chartLanguage] N) :=
  iso_of_exact_above u.1 v.1 (exact_above_determining u hm) (exact_above_determining v hn)
    C xs ys src dst (fun _ h => h) (fun _ h => h)

def boundedClass (ξ : Ordinal.{0}) (K : ℕ∞) : RequestClass ξ := fun _ _ _ D =>
  (D.tables.grade (finalTop D.label) : ℕ∞) ≤ K

theorem iso_of_grade_generic [Countable M] [Countable N] {l : M → Stamp} {k : N → Stamp}
    (u : Receiver ξ l) (v : Receiver ξ k) (K : ℕ∞)
    (hm : ExactAbove l ∅ (boundedClass ξ K)) (hn : ExactAbove k ∅ (boundedClass ξ K)) :
    Nonempty (M ≃[chartLanguage] N) := by
  let D := (Chart.allTop Uniform.emptyChart).promote (show 0 ≤ ξ from bot_le)
  apply iso_of_exact_above u.1 v.1 hm hn D Fin.elim0 Fin.elim0
  · exact ⟨names_empty u.1,fun i => Fin.elim0 i⟩
  · exact ⟨names_empty v.1,fun i => Fin.elim0 i⟩
  · exact Set.empty_subset _
  · exact Set.empty_subset _

end VCSimpler.Reading
