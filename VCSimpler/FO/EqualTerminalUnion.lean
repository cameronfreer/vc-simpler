module

public import VCSimpler.FO.EqualTerminalLifts
public import VCSimpler.FO.UnsignedUnionRounds

/-! # Pasting the two attaining rows of a labelled unsigned union -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.EqualTerminal

open Finset UnsignedCode System.LinearLabels VCSimpler.FO.Unsigned.Union Union.Rounds
open scoped Classical

variable {J : Type} [LinearOrder J] {n : ℕ}
  {p q F G : Data (Fin n)} {C D B A T : Finset (Fin n)} {l : Fin n → Mark J}

/-- A row has a departure strictly before its grade. -/
def Low (F : Data (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∃ x ∈ B, F.row B x < F.grade B

theorem cuts_full_iff (F : Data (Fin n)) (B : Finset (Fin n)) :
    F.cuts B (F.grade B) = B ↔ ¬ Low F B := by
  constructor
  · rintro full ⟨x,hx,lt⟩
    have hit : x ∈ F.cuts B (F.grade B) := full.symm ▸ hx
    exact lt.not_ge (mem_filter.mp hit).2
  · intro h
    exact filter_true_of_mem fun x hx => le_of_not_gt fun lt => h ⟨x,hx,lt⟩

/-- Labelled rows on the common carrier, after the ordinary union has
realized the occupied rounds. -/
structure Compatible (F : Data (Fin n)) (C D T : Finset (Fin n)) : Prop where
  grade : F.grade (T ∩ C) = F.grade (T ∩ D)
  agree : ∀ x ∈ T ∩ (C ∩ D), F.row (T ∩ C) x = F.row (T ∩ D) x
  low : Low F (T ∩ C) ↔ Low F (T ∩ D)

variable (h : Raw p q C D F) (r : Compatible F C D T)

include h r in
theorem update : ∃ G, Final.Update F G C D T (F.row (T ∩ D)) := by
  let v := fun x => if x ∈ T then
    (if x ∈ C then F.row (T ∩ C) x else F.row (T ∩ D) x) else 0
  have left (x) (hx : x ∈ T ∩ C) : v x = F.row (T ∩ C) x := by
    simp [v, (mem_inter.mp hx).1, (mem_inter.mp hx).2]
  have right (x) (hx : x ∈ T ∩ D) : v x = F.row (T ∩ D) x := by
    obtain ⟨xt,xd⟩ := mem_inter.mp hx
    by_cases xc : x ∈ C
    · exact (left x (mem_inter.mpr ⟨xt,xc⟩)).trans
        (r.agree x (mem_inter.mpr ⟨xt,mem_inter.mpr ⟨xc,xd⟩⟩))
    · simp [v,xt,xc]
  have bounds (x) (hx : x ∈ T) : 0 < v x ∧ v x ≤ F.grade (T ∩ C) := by
    have mem : x ∈ C ∪ D := by rw [h.cover]; exact mem_univ _
    rcases mem_union.mp mem with xc | xd
    · have a := mem_inter.mpr ⟨hx,xc⟩
      rw [left x a]
      exact ⟨F.positive a,F.le a⟩
    · have a := mem_inter.mpr ⟨hx,xd⟩
      rw [right x a,r.grade]
      exact ⟨F.positive a,F.le a⟩
  let G : Data (Fin n) := {
    part := F.part
    grade := finalGrade F.grade C D T
    row := fun B => if B = T then v else F.row B
    empty := (h.square.final_eq_on_side T (.inl (empty_subset _))).trans F.empty
    bound := fun B => h.square.final_card T (by rw [h.cover]; exact subset_univ _)
      (F.bound _) (F.bound _)
    positive := by
      intro B x hx
      split
      · rename_i eq; subst B; exact (bounds x hx).1
      · exact F.positive hx
    le := by
      intro B x hx
      split
      · rename_i eq; subst B; rw [grade_at r.grade]; exact (bounds x hx).2
      · rename_i ne; rw [finalGrade,ite_eq_right ne]; exact F.le hx
    outside := by
      intro B x hx
      split
      · rename_i eq; subst B; simp [v,hx]
      · exact F.outside hx }
  refine ⟨G,rfl,rfl,fun B ne => ite_eq_right ne,?_,?_⟩
  · simpa only [G,ite_true] using left
  · simpa only [G,ite_true] using right

variable (u : Final.Update F G C D T (F.row (T ∩ D)))

include h u in
theorem inherited (side : A ⊆ C ∨ A ⊆ D) : SameOn F G A := by
  refine ⟨fun _ _ => by rw [u.parts],?_,?_⟩
  · intro B sub
    rw [u.grades,h.square.final_eq_on_side T (side.imp (sub.trans ·) (sub.trans ·))]
  · intro B sub x hx
    by_cases eq : B = T
    · subst B
      rcases side with ac | ad
      · have tc := sub.trans ac
        have e := u.left x (mem_inter.mpr ⟨hx,tc hx⟩)
        rwa [inter_eq_left.mpr tc, eq_comm] at e
      · have td := sub.trans ad
        have e := u.right x (mem_inter.mpr ⟨hx,td hx⟩)
        rwa [inter_eq_left.mpr td, eq_comm] at e
    · rw [u.old B eq]

include h r u

/-- On each proper part the new restriction is witnessed by a single old
mask of the same grade. At the exceptional mask use its enclosing side. -/
private theorem inner (B : Finset (Fin n)) (a : F.part A) (side : A ⊆ C ∨ A ⊆ D) :
    Legal G.part G.grade G.cuts (B ∩ A) (fun t => G.cuts B t ∩ A) ∧
    (G.grade (B ∩ A) = G.grade B → ∀ x ∈ B ∩ A, G.row B x = G.row (B ∩ A) x) := by
  have same := inherited h u side
  have witness : ∃ U, U ∩ A = B ∩ A ∧ F.grade U = G.grade B ∧
      ∀ x ∈ B ∩ A, G.row B x = F.row U x := by
    by_cases bt : B = T
    · subst B
      rcases side with ac | ad
      · refine ⟨T ∩ C, by rw [inter_assoc, inter_eq_right.mpr ac], ?_, ?_⟩
        · rw [u.grades, grade_at r.grade]
        · exact fun x hx => u.left x (mem_inter.mpr ⟨(mem_inter.mp hx).1,ac (mem_inter.mp hx).2⟩)
      · refine ⟨T ∩ D, by rw [inter_assoc, inter_eq_right.mpr ad], ?_, ?_⟩
        · rw [u.grades, grade_at r.grade, r.grade]
        · exact fun x hx => u.right x (mem_inter.mpr ⟨(mem_inter.mp hx).1,ad (mem_inter.mp hx).2⟩)
    · exact ⟨B,rfl,by rw [u.grades,finalGrade,ite_eq_right bt],fun x _ => congrFun (u.old B bt) x⟩
  obtain ⟨U,tr,gr,row⟩ := witness
  have cuts (t) : G.cuts B t ∩ A = F.cuts U t ∩ A := by
    ext x
    have iff : x ∈ U ∩ A ↔ x ∈ B ∩ A := by rw [tr]
    by_cases hx : x ∈ B ∩ A
    · simp only [Data.cuts,mem_inter,mem_filter,row x hx]
      simp only [mem_inter] at iff
      tauto
    · simp only [Data.cuts,mem_inter,mem_filter] at iff hx ⊢
      tauto
  constructor
  · have leg := h.laws.legal U A a
    rw [tr] at leg
    simp only [cuts]
    exact same.transfer (by rw [u.parts]; exact h.laws.inter) (by rwa [u.parts])
      inter_subset_right leg
  · intro tie x hx
    have old := h.laws.agree U A a (by rw [tr,same.grade _ inter_subset_right,gr,tie])
    rw [tr] at old
    exact (row x hx).trans ((old x hx).trans (same.row _ inter_subset_right x hx))

/-- Both top cuts are full together. This is exactly where matching
low status enters the verification of the row. -/
private theorem terminal_move : Change F.part (finalGrade F.grade C D T) T
    (G.cuts T (G.grade T)) := by
  have sub : T ⊆ C ∪ D := by rw [h.cover]; exact subset_univ _
  have grade : G.grade T = F.grade (T ∩ C) := by rw [u.grades,grade_at r.grade]
  have left : G.cuts T (G.grade T) ∩ C = F.cuts (T ∩ C) (F.grade (T ∩ C)) := by
    rw [Final.left_cuts u,grade]
  have right : G.cuts T (G.grade T) ∩ D = F.cuts (T ∩ D) (F.grade (T ∩ D)) := by
    rw [Final.right_cuts u,grade,r.grade]; rfl
  apply (change_iff h.square r.grade (by rw [h.cover]; exact h.laws.whole) sub).mpr
  constructor
  · apply (h.square.change_iff (W := G.cuts T (G.grade T)) sub (filter_subset _ _)).mpr
    rw [left,right]
    exact ⟨(h.laws.whole_legal _).start,(h.laws.whole_legal _).start⟩
  · intro _ fix
    rw [left,right,cuts_full_iff,cuts_full_iff, r.low] at fix
    have full := fix.elim id id
    have cl := (cuts_full_iff _ _).mpr (r.low.not.mpr full)
    have cr := (cuts_full_iff _ _).mpr full
    calc
      _ = G.cuts T (G.grade T) ∩ (C ∪ D) := by rw [h.cover,inter_univ]
      _ = T := by rw [inter_union_distrib_left,left,right,cl,cr,
        ← inter_union_distrib_left,h.cover,inter_univ]

private theorem whole (B : Finset (Fin n)) : Legal G.part G.grade G.cuts B (G.cuts B) := by
  refine ⟨fun _ ht => G.cuts_low B ht,G.cuts_nested B,.inl (fun _ _ => rfl),?_,?_⟩
  · rw [u.parts]
    by_cases bt : B = T
    · subst B
      exact u.grades.symm ▸ terminal_move h r u
    · have grd : G.grade B = F.grade B := by rw [u.grades,finalGrade,ite_eq_right bt]
      rw [grd,Final.old_cuts u bt,u.grades]
      exact (change_iff h.square r.grade (by rw [h.cover]; exact h.laws.whole)
        (by rw [h.cover]; exact subset_univ _)).mpr
        ⟨(h.laws.whole_legal _).start,fun e => (bt e).elim⟩
  · intro t ht
    rw [cuts_high G B (Nat.lt_succ_of_le ht)]
    exact Change.empty G.grade_zero_iff _

theorem laws : Laws G := by
  have restriction (B A) (a : F.part A) :
      Legal G.part G.grade G.cuts (B ∩ A) (fun t => G.cuts B t ∩ A) ∧
      (G.grade (B ∩ A) = G.grade B → ∀ x ∈ B ∩ A, G.row B x = G.row (B ∩ A) x) := by
    rcases h.square.proper A a with rfl | side
    · rw [h.cover]
      simp only [inter_univ]
      exact ⟨whole h r u B,fun _ _ _ => trivial⟩
    · exact inner h r u B a side
  refine ⟨by rw [u.parts]; exact h.laws.empty,by rw [u.parts]; exact h.laws.whole,
    by rw [u.parts]; exact h.laws.single,by rw [u.parts]; exact h.laws.inter,?_,?_,?_,?_⟩
  · intro B A a
    rw [u.parts] at a
    rw [u.grades]
    simpa only [inter_univ] using h.square.final_mono T B a h.laws.whole (subset_univ _)
  · intro B A a
    rw [u.parts] at a
    exact (restriction B A a).1
  · intro B A a
    rw [u.parts] at a
    exact (restriction B A a).2
  · rw [u.parts,u.grades]
    exact fun B _ a => lifts h.square r.grade (by rw [h.cover]; exact h.laws.whole)
      (by rw [h.cover]; exact subset_univ B) h.laws.lifts a

/-- An occupied round keeps the terminal remainder at every threshold. -/
theorem labelled (eq : T = last l) (lab : Labelled F l) : Labelled G l := by
  subst T
  apply of_whole (laws h r u)
  intro i
  have old : Legal F.part F.grade F.cuts (mask l i) (seq l i) := lab i univ h.laws.whole
  have move {U V} (red : Change F.part F.grade U V) (sub : last l ⊆ V) :
      Change G.part G.grade U V := by
    rw [u.parts,u.grades]
    apply (change_iff h.square r.grade (by rw [h.cover]; exact h.laws.whole)
      (by rw [h.cover]; exact subset_univ _)).mpr
    exact ⟨red,fun e _ => Finset.Subset.antisymm red.1 (e.symm ▸ sub)⟩
  by_cases same : mask l i = last l
  · have full (k) : seq l i k = mask l i :=
      Finset.Subset.antisymm (filter_subset _ _) (by rw [same]; exact last_subset l i k)
    refine ⟨old.positive,old.nested,Or.inr (fun t _ => full t),?_,?_⟩
    · rw [full]; exact Change.refl _
    · intro t _; rw [full,full]; exact Change.refl _
  · have gr : G.grade (mask l i) = F.grade (mask l i) := by
      rw [u.grades,finalGrade,ite_eq_right same]
    refine ⟨old.positive,old.nested,?_,?_,?_⟩
    · simp only [gr,Final.old_cuts u same]
      exact old.cap
    · rw [gr]; exact move old.start (last_subset _ _ _)
    · rw [gr]; exact fun t ht => move (old.step t ht) (last_subset _ _ _)

omit r u in
/-- Equal-grade counterpart of the two raw union cases, before completion. -/
theorem join (lab : Labelled F l) (compat : Compatible F C D (last l)) :
    ∃ G, Joined p q C D l G := by
  obtain ⟨G,upd⟩ := update h compat
  exact ⟨G,laws h compat upd,labelled h compat upd rfl lab,
    h.left.trans (inherited h upd (.inl (Subset.refl _))),
    h.right.trans (inherited h upd (.inr (Subset.refl _))),
    by rw [upd.parts]; exact h.parts,
    by rw [upd.grades,grade_at compat.grade,h.left.grade _ inter_subset_right],
    fun x hx => (upd.left x hx).trans (h.left.row _ inter_subset_right x hx).symm⟩

end VCSimpler.FO.Unsigned.EqualTerminal
