module

public import VCSimpler.FO.SupportGradeBound
public import VCSimpler.FO.UnsignedChain
public import VCSimpler.FO.AuxiliaryLower

/-! # Deletion on a family of labelled faces

To witness large grades at each round, it suffices to count singleton
generators in a face. Restricting to their ideal avoids having to
calculate the grades of any other pieces at that round.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned

open Finset Ordinal UnsignedCode VCSimpler.FO.Unsigned.System System.LinearLabels
open scoped Classical ENat

namespace SupportGrade.Diagram

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
    {D : Diagram ι X} {I : Finset ι} {B : Finset X}

/-- Each active singleton generator gives a unit of grade, even if
there are other active cells with arbitrary predecessor sets. -/
theorem generators_le_grade (hi : D.Ideal I) {Q : Finset ι} (sub : Q ⊆ I)
    (seed : ∀ j ∈ Q, D.pred j = ∅ ∧ (D.cell j).card = 1 ∧ D.cell j ⊆ B) :
    Q.card ≤ D.grade I B := by
  have hq : D.Ideal Q := fun j hj => by rw [(seed j hj).1]; exact empty_subset _
  refine le_trans ?_ (D.grade_mono hq hi sub B)
  rw [grade_remaining hq Q (fun j hj => ⟨(seed j hj).1,(seed j hj).2.1⟩)
    (fun j hj out => (out hj).elim), inter_self]
  rw [filter_true_of_mem (s := Q) ?_]
  intro j hj
  rw [inter_eq_right.mpr (seed j hj).2.2,← card_pos,(seed j hj).2.1]
  decide

end SupportGrade.Diagram

namespace Atlas

variable {X J : Type} [DecidableEq X] [LinearOrder J] (a : Atlas X) (l : X → Mark J)

/-- All the labels on a finite tuple can be checked in any one face covering it. -/
theorem lawful_of_faces
    (legal : ∀ {n} {f : Fin n ↪ X} {D}, a.chart f D → Labelled D (l ∘ f)) (i : J) :
    a.system.Lawful (start l i) (fun x => time i (l x)) := by
  intro C hc
  obtain ⟨n,f,D,ch,sub⟩ := a.cover C
  obtain ⟨B,_,rfl⟩ := subset_map_iff.mp sub
  apply lawful_on_chart a.system l f (a.closed ch) _ i B hc
  rw [a.enumerate_eq ch]
  exact legal ch

/-- Each round has arbitrarily many singleton seeds in some labelled face. -/
def Seeded (a : Atlas X) (l : X → Mark J) : Prop :=
  ∀ i : J, ∀ m : ℕ, ∃ n, ∃ (f : Fin n ↪ X) (D : Data (Fin n)),
    a.chart f D ∧ ∃ (ι : Type) (_ : DecidableEq ι) (F : SupportGrade.Diagram ι (Fin n))
      (I Q : Finset ι), F.Ideal I ∧ D.grade = F.grade I ∧ Q ⊆ I ∧ m < Q.card ∧
        ∀ j ∈ Q, F.pred j = ∅ ∧ ∃ x, F.cell j = {x} ∧ l (f x) = some (i,1)

variable {a l}

theorem Seeded.high (h : a.Seeded l) (i : J) : a.system.K (start l i) = ⊤ := by
  apply (a.system.K_eq_top_iff _).mpr
  intro m
  obtain ⟨n,f,D,ch,ι,dec,F,I,Q,hi,g,sub,lt,seed⟩ := h i m
  refine ⟨⟨univ.map f,a.closed ch⟩,lt_of_lt_of_le lt ?_⟩
  change Q.card ≤ a.data.grade (trace (start l i) (univ.map f))
  unfold trace
  rw [filter_map,a.grade_map ch,g]
  apply SupportGrade.Diagram.generators_le_grade hi sub
  intro j hj
  obtain ⟨e,x,s,z⟩ := seed j hj
  rw [s]
  exact ⟨e,card_singleton _,singleton_subset_iff.mpr (mem_filter.mpr
    ⟨mem_univ _,by simp [start,z,present]⟩)⟩

theorem Seeded.schedule (h : a.Seeded l)
    (legal : ∀ {n} {f : Fin n ↪ X} {D}, a.chart f D → Labelled D (l ∘ f)) :
    Schedule a.system (erase ∘ l) (w J) := by
  constructor
  · intro β lt
    obtain ⟨i,rfl⟩ := rank_surj lt
    simp only [live_rank,Function.comp_apply,erase_time]
    exact a.lawful_of_faces l legal i.val
  · intro β lt
    obtain ⟨i,rfl⟩ := rank_surj lt
    rw [live_rank]
    exact h.high i.val
  · intro β lt
    obtain ⟨i,rfl⟩ := rank_surj lt
    obtain ⟨n,f,D,ch,ι,dec,F,I,Q,hi,g,sub,pos,seed⟩ := h i.val 0
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨_,x,_,z⟩ := seed j hj
    exact ⟨f x,1,by simp [z,LinearLabels.erase,i.property]⟩

/-- For a well-order with all points labelled, the system stops exactly
at its order type with terminal grade zero. -/
theorem Seeded.exhausted {α : Ordinal.{0}} {marks : X → Mark α.ToType}
    (h : a.Seeded marks)
    (legal : ∀ {n} {f : Fin n ↪ X} {D}, a.chart f D → Labelled D (marks ∘ f))
    (all : ∀ x, marks x ≠ none) :
    a.system.IsHeight α ∧ a.system.remaining α = ∅ := by
  have sch := h.schedule legal
  have empty : live (erase ∘ marks) (w α.ToType) = ∅ := by
    rw [live_end]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x
    obtain ⟨⟨i,d⟩,eq⟩ := Option.ne_none_iff_exists'.mp (all x)
    change ¬ survives (marks x)
    rw [eq]
    exact fun no => no (wellFounded_lt.apply i)
  have stop := sch.isHeight (by rw [empty]; rintro ⟨_,x,hx,_⟩; exact hx)
  have none := (sch.remaining_eq le_rfl).trans empty
  rw [w_toType] at stop none
  exact ⟨stop,none⟩

end Atlas
end VCSimpler.FO.Unsigned
