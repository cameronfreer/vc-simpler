module

public import VCSimpler.FO.TerminalConstruction

/-! # Finite grades at height zero

Start with a cardinality block and repeatedly attach a two-point block
of grade one along a singleton. The singleton already has the whole
grade of the new block, so strong amalgamation adds a point without
raising the grade. This works even when the initial grade is one.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

open Finset UnsignedCode Union.Rounds Chain
open scoped Classical

namespace ZeroTerminal

/-- On at most one point the numerical data are forced by the bounds. -/
private def smallEmbedding {m n : ℕ} {p : Data (Fin m)} {q : Data (Fin n)}
    (hp : Laws p) (hq : Laws q) (small : m ≤ 1) (f : Fin m ↪ Fin n) :
    UnsignedCode.Embedding p q := by
  have part {d : ℕ} {r : Data (Fin d)} (h : Laws r) (B : Finset (Fin d))
      (le : B.card ≤ 1) : r.part B := by
    rcases eq_empty_or_nonempty B with rfl | ⟨x,hx⟩
    · exact h.empty
    · have eq : {x} = B := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simpa)
      rw [← eq]
      exact h.single x
  have size (B : Finset (Fin m)) : B.card ≤ 1 := (card_le_univ _).trans (by simpa)
  have image (B : Finset (Fin m)) : q.part (B.map f) := part hq _ (by rw [card_map]; exact size B)
  have eq : p = q.pullback f := by
    apply determined (n := 1) p id Function.injective_id (by simpa)
    · exact fun B => iff_of_true (part hp _ (size B)) (image B)
    · intro a u v
      rw [show a = fun _ => a 0 from funext fun x => congrArg a (Subsingleton.elim x 0),
        diagonal, diagonal]
  exact ⟨f, image _, fun B => by rw [eq]; rfl, fun B => by rw [eq]; rfl,
    fun B x => by rw [eq]; rfl⟩

/-- Every nonempty subset of this pair has grade one. -/
private def pair : Data (Fin 2) where
  part _ := True
  grade B := min 1 B.card
  row B x := if x ∈ B then 1 else 0
  empty := by simp
  bound _ := min_le_right _ _
  positive hx := by simp [hx]
  le hx := by rw [ite_eq_left hx]; exact le_min le_rfl (card_pos.mpr ⟨_,hx⟩)
  outside hx := ite_eq_right hx

private theorem pair_grade {B : Finset (Fin 2)} {x : Fin 2} (hx : x ∈ B) :
    pair.grade B = 1 :=
  min_eq_left (card_pos.mpr ⟨x,hx⟩)

private theorem pair_laws : Laws pair := by
  refine ⟨trivial, trivial, fun _ => trivial, fun _ _ _ _ => trivial, ?_, ?_, ?_, ?_⟩
  · intro B A _
    exact min_le_min le_rfl (card_le_card inter_subset_left)
  · intro B A _
    have stay : Legal pair.part pair.grade pair.cuts (B ∩ A) (fun _ => B ∩ A) :=
      ⟨fun _ _ => rfl, fun _ => Subset.refl _, .inr (fun _ _ => rfl),
        Change.refl _, fun _ _ => Change.refl _⟩
    have eq : (fun t => pair.cuts B t ∩ A) =
        fun t => if t ≤ 1 then B ∩ A else ∅ := by
      funext t
      split
      · rename_i low
        rw [pair.cuts_low B low]
      · rename_i high
        have lt : pair.grade B < t := lt_of_le_of_lt (min_le_left _ _) (lt_of_not_ge high)
        rw [Union.cuts_high pair B lt, empty_inter]
    rw [eq]
    exact stay.truncate pair.grade_zero_iff (min_le_left _ _)
  · intro B A _ _ x hx
    simp [pair, hx, (mem_inter.mp hx).1]
  · intro B A _ R change
    rcases eq_empty_or_nonempty R with rfl | ⟨x,hx⟩
    · exact ⟨∅, Change.empty pair.grade_zero_iff _, empty_inter _, rfl⟩
    -- Keeping one point forces the entire trace to stay.
    have mem := change.1 hx
    have eq : R = B ∩ A := change.rigid (A := {x}) (F := univ) trivial trivial
      (subset_univ _) (subset_univ _)
      (by rw [inter_singleton_of_mem mem, pair_grade (mem_singleton_self x), pair_grade mem])
      (by rw [inter_singleton_of_mem hx, inter_singleton_of_mem mem])
    exact ⟨B, Change.refl _, eq.symm, (pair_grade (mem_inter.mp mem).1).trans (pair_grade hx).symm⟩

private theorem pair_admissible : Admissible pair := by
  refine admissible_iff.mpr ⟨pair_laws, ?_, ?_⟩
  · intro m lt q e
    have empty := (e.part ∅).mpr trivial
    have whole := (e.part univ).mpr trivial
    interval_cases m
    · exact (admissible_empty_iff q).mpr empty
    · exact (admissible_singleton_iff q).mpr ⟨empty,whole⟩
  · intro E _ lt a _ A i _ d small D hd j _
    have : d = 0 := by omega
    subst d
    exact ⟨smallEmbedding hd.laws pair_laws (by decide) (nilEmb _), fun x => (j x).elim0⟩

private theorem last_all {n : ℕ} (w : Fin n → Mark Empty) : last w = univ :=
  filter_true_of_mem fun _ _ => Subsingleton.elim _ _

/-- Glue the first point of the pair to an old point. Strong overlap
ensures that the second point is new. -/
private theorem grow (S : Stage Empty) (pos : 0 < S.finalGrade) :
    ∃ T : Stage Empty, T.finalGrade = S.finalGrade ∧ S ≤ T ∧ S.size < T.size := by
  have size : 0 < S.size := pos.trans_le
    ((S.data.bound _).trans ((card_le_univ _).trans (by simp)))
  let i := smallEmbedding (cardinalBlock.laws 1) S.adm.laws le_rfl
    ⟨fun _ => ⟨0,size⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  let j := smallEmbedding (cardinalBlock.laws 1) pair_laws le_rfl
    ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  have lab : Labelled pair (fun _ => (none : Mark Empty)) := fun x => nomatch x
  obtain ⟨n,F,z,b,c,h,grade⟩ :=
    ExactAmalgam.case_a S.adm S.legal pair_admissible lab i j
      (fun _ => Subsingleton.elim _ _) (by rw [last_all, last_all]; simp [pair, cardinalBlock])
  have missed : ¬ Function.Surjective b := by
    intro onto
    obtain ⟨x,hx⟩ := onto (c 1)
    obtain ⟨a,_,ha⟩ := h.overlap x 1 hx
    exact (by decide : (0 : Fin 2) ≠ 1) ha
  obtain ⟨T,le,sz,_,⟨d,_,_⟩,_⟩ := S.place h.admitted h.labelled b h.left
  refine ⟨T, ?_, le, ?_⟩
  · have full : univ.map d.toEmbedding = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [sz])
    rw [Stage.finalGrade, last_all, ← full, d.grade, ← last_all z]
    exact grade
  · rw [sz]
    simpa using Fintype.card_lt_of_injective_not_surjective b b.toEmbedding.injective missed

private theorem chain (k : ℕ) (pos : 0 < k) :
    ∃ S : ℕ → Stage Empty, Growing S ∧ ∀ i, (S i).finalGrade = k := by
  let init : Stage Empty := ⟨k, cardinalBlock k, fun _ => none,
    cardinalBlock.admissible k, cardinalBlock.blank Empty k, Equiv.refl _⟩
  have base : init.finalGrade = k := by
    rw [Stage.finalGrade, last_all]
    simp [init, cardinalBlock]
  let Good := {T : Stage Empty // T.finalGrade = k}
  choose next keep step bigger using fun T : Good => grow T.val (by rw [T.property]; exact pos)
  let S : ℕ → Good := Nat.rec ⟨init,base⟩
    (fun _ T => ⟨next T, (keep T).trans T.property⟩)
  have sizes : StrictMono (fun i => (S i).val.size) :=
    strictMono_nat_of_lt_succ fun i => bigger (S i)
  exact ⟨fun i => (S i).val, ⟨monotone_nat_of_le_succ (fun i => step (S i)),
    fun n => ⟨n, sizes.id_le n⟩⟩, fun i => (S i).property⟩

end ZeroTerminal

/-- Every positive finite grade occurs on the full remainder at height zero. -/
theorem realize_grade_zero_height_of_pos (k : ℕ) (pos : 0 < k) :
    ∃ s : System ℕ, s.IsHeight 0 ∧ s.K (s.remaining 0) = (k : ℕ∞) := by
  obtain ⟨S,h,eq⟩ := ZeroTerminal.chain k pos
  have all : {x | h.marks x = none} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  have grade : h.atlas.system.K (h.atlas.system.remaining 0) = (k : ℕ∞) := by
    rw [remaining_zero, ← all]
    exact h.grade eq
  refine ⟨h.atlas.system, ⟨?_, fun _ lt => (not_lt_zero lt).elim⟩, grade⟩
  exact fun active => ENat.natCast_ne_top k (grade.symm.trans active.1)

end VCSimpler.FO.Unsigned.System.LinearLabels
