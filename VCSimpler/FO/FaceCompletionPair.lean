module

public import VCSimpler.FO.FaceCompletionRequests

/-! # Grade-one pairs and the trivial requests of small parts
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}


def pair : Data (Fin 2) where
  part _ := True
  grade B := min 1 B.card
  row B x := if x ∈ B then 1 else 0
  empty := by simp
  bound _ := min_le_right _ _
  positive hx := by simp [hx]
  le hx := by rw [ite_eq_left hx]; exact le_min le_rfl (card_pos.mpr ⟨_,hx⟩)
  outside hx := ite_eq_right hx

theorem pair_grade {B} (ne : (B : Finset (Fin 2)).Nonempty) : pair.grade B = 1 :=
  min_eq_left (card_pos.mpr ne)

theorem pair_rigid {B W} (red : Change pair.part pair.grade B W) (ne : W.Nonempty) :
    W = B := by
  obtain ⟨x,hx⟩ := ne
  have wb : B ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr (red.1 hx))
  exact red.rigid (A := {x}) (F := B) trivial trivial (singleton_subset_iff.mpr (red.1 hx))
    (Subset.refl _) (by rw [wb,pair_grade (singleton_nonempty _),pair_grade ⟨x,red.1 hx⟩])
    (by rw [wb]; exact inter_eq_right.mpr (singleton_subset_iff.mpr hx))

theorem pair_laws : Laws pair := by
  refine ⟨trivial,trivial,fun _ => trivial,fun _ _ _ _ => trivial,
    fun _ _ _ => min_le_min le_rfl (card_le_card inter_subset_left),?_,?_,?_⟩
  · intro B A _
    have le : pair.grade (B ∩ A) ≤ 1 := min_le_left _ _
    refine ⟨fun t ht => by rw [Data.cuts_low _ _ ht],
      fun t => inter_subset_inter_right (pair.cuts_nested B t),
      .inr (fun t ht => by rw [Data.cuts_low _ _ (ht.trans le)]),?_,?_⟩
    · rw [Data.cuts_low _ _ le]; exact Change.refl _
    · intro t _
      cases t with
      | zero =>
        rw [Data.cuts_low _ _ (by decide),Data.cuts_low _ _ (by decide)]
        exact Change.refl _
      | succ t =>
        have low : pair.grade B ≤ 1 := min_le_left _ _
        rw [Union.cuts_high _ _ (by omega : pair.grade B < t+1+1),empty_inter]
        exact Change.empty pair.grade_zero_iff _
  · intro B A _ _ x hx
    simp [pair,hx,(mem_inter.mp hx).1]
  · intro B A _ R red
    rcases eq_empty_or_nonempty R with rfl | ne
    · exact ⟨∅,Change.empty pair.grade_zero_iff _,empty_inter _,rfl⟩
    have eq := pair_rigid red ne
    exact ⟨B,Change.refl _,eq.symm,
      (pair_grade (ne.mono (red.1.trans inter_subset_left))).trans (pair_grade ne).symm⟩

theorem pair_admissible : Admissible pair := by
  refine admissible_iff.mpr ⟨pair_laws,?_,?_⟩
  · intro m lt q i
    have em := (i.part ∅).mpr trivial
    interval_cases m
    · exact (admissible_empty_iff _).mpr em
    · exact (admissible_singleton_iff _).mpr ⟨em,(i.part _).mpr trivial⟩
  · intro E _ lt a _ A i _ d sm D hd j _
    have : d = 0 := by omega
    subst d
    let e : Fin 0 ↪ Fin 2 := ⟨Fin.elim0,fun x => x.elim0⟩
    have em (B : Finset (Fin 0)) : B = ∅ := eq_empty_iff_forall_notMem.mpr fun x => x.elim0
    refine ⟨⟨e,trivial,?_,?_,fun _ x => x.elim0⟩,fun x => (j x).elim0⟩
    · intro B
      rw [em B]; exact iff_of_true hd.laws.empty trivial
    · intro B; rw [em B,map_empty,D.empty,pair.empty]

def point {p : Data (Fin n)} (h : Laws p) (x : Fin n) : Embedding (baseData 1) p := by
  let f : Fin 1 ↪ Fin n := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
  have all : (univ : Finset (Fin 1)) = {0} := by decide
  have one : p.grade {x} = 1 := by
    have b := p.bound {x}
    rw [card_singleton] at b
    exact le_antisymm b ((p.positive (mem_singleton_self x)).trans_le (p.le (mem_singleton_self x)))
  have casesB (B : Finset (Fin 1)) : B = ∅ ∨ B = {0} := by
    rcases eq_empty_or_nonempty B with e | ⟨y,hy⟩
    · exact .inl e
    exact .inr (Subset.antisymm (by rw [← all]; exact subset_univ _)
      (singleton_subset_iff.mpr (by rwa [Subsingleton.elim (0 : Fin 1) y])))
  refine ⟨f,by rw [all,map_singleton]; exact h.single _,?_,?_,?_⟩
  · intro B
    refine iff_of_true trivial ?_
    rcases casesB B with rfl | rfl
    · rw [map_empty]; exact h.empty
    · rw [map_singleton]; exact h.single _
  · intro B
    rcases casesB B with rfl | rfl
    · rw [map_empty,p.empty]; rfl
    · rw [map_singleton]; exact one.trans (card_singleton (0 : Fin 1)).symm
  · intro B y
    rcases casesB B with rfl | rfl
    · rw [map_empty,p.outside (notMem_empty _),Data.outside _ (notMem_empty _)]
    · rw [map_singleton,Subsingleton.elim y 0]
      change p.row {x} x = _
      exact (le_antisymm ((p.le (mem_singleton_self x)).trans one.le)
        (p.positive (mem_singleton_self x))).trans (by simp [baseData])

theorem trivial_small (i : Embedding A P.p)
    (hd : Admissible D) (j : Embedding A D) (same : D.grade univ = A.grade univ)
    (sm : d ≤ 1) : ∃ v : Embedding D P.p, ∀ x, v (j x) = i x := by
  have eq : a = d := by
    apply j.le.eq_or_lt.resolve_right
    intro lt
    have zero : a = 0 := by omega
    have em : (univ : Finset (Fin a)) = ∅ := card_eq_zero.mp (by simpa using zero)
    rw [em,A.empty,D.grade_zero_iff] at same
    have : d = 0 := by simpa using congrArg Finset.card same
    omega
  subst d
  have onto : Function.Surjective j := Finite.injective_iff_surjective.mp j.toEmbedding.injective
  obtain ⟨inv,back⟩ := j.inverse onto (hd.of_embedding j).laws
  exact ⟨inv.trans i,fun x => congrArg i.toEmbedding (back x)⟩

end
end VCSimpler.FO.Unsigned.FaceCompletion
