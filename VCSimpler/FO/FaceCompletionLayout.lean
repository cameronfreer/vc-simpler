module

public import VCSimpler.FO.FaceCompletionRecords

/-! # Retained proper faces and internal parts as sources for later pieces
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}

open SupportGrade SupportRow
variable {X : Type} [DecidableEq X] {I H : Finset ℕ} {j : ℕ} {B C : Finset X}
  {f : Fin P.n ↪ X} {g : Fin Q.n ↪ X}


variable {T U : Diagram ℕ X} {L M : Records X J}

/-- Availability of an old part as a root. The second clause records
an entire previously computed ideal, including its numerical data. -/
def Source (T : Diagram ℕ X) (L : Records X J) (I : Finset ℕ) (C : Finset X) : Prop :=
  (∃ j ∈ I, C ⊆ T.cell j) ∨
    ∃ H, T.Retained H ∧ H ⊆ I ∧ T.carrier H = C ∧ T.Matches H ∧
      ∀ B ⊆ C, plan T L H B = T.data.cuts B

omit [LinearOrder J] in
theorem Source.mono (s : Source T L H C) (sub : H ⊆ I) : Source T L I C := by
  rcases s with ⟨i,hi,sm⟩ | ⟨V,hv,vh,eq,mt,ct⟩
  · exact .inl ⟨i,sub hi,sm⟩
  exact .inr ⟨V,hv,vh.trans sub,eq,mt,ct⟩

omit [LinearOrder J] in
theorem Source.located (s : Source T L I C) : T.Located I C := by
  rcases s with c | ⟨H,h,hi,eq,_⟩
  · exact .inl c
  exact .inr ⟨H,h.ideal,hi,eq⟩

omit [LinearOrder J] in
theorem located_transfer (ag : Agree T U L M I) (hi : H ⊆ I)
    (loc : T.Located H C) : U.Located H C := by
  rcases loc with ⟨j,hj,b⟩ | ⟨W,w,wh,e⟩
  · exact .inl ⟨j,hj,by rw [← ag.cell j (hi hj)]; exact b⟩
  · exact .inr ⟨W,(ag.ideal_iff (wh.trans hi)).mp w,wh,(ag.carrier (wh.trans hi)).symm.trans e⟩

omit [LinearOrder J] in
theorem retained_transfer (ag : Agree T U L M I) (hi : H ⊆ I)
    (h : T.Retained H) (same : Union.SameOn T.data U.data (T.carrier H)) : U.Retained H := by
  refine ⟨(ag.ideal_iff hi).mp h.ideal,?_,?_⟩
  · rw [← ag.carrier hi]
    exact (same.part _ (Subset.refl _)).mp h.part
  intro E e sub
  rw [← ag.carrier hi] at sub
  rcases h.cases ((same.part _ sub).mpr e) sub with ⟨j,hj,b⟩ | ⟨W,w,wh,eq,loc⟩
  · exact .inl ⟨j,hj,by rw [← ag.cell j (hi hj)]; exact b⟩
  · refine .inr ⟨W,(ag.ideal_iff (wh.trans hi)).mp w,wh,
      (ag.carrier (wh.trans hi)).symm.trans eq,?_⟩
    intro A a ae
    exact located_transfer ag (wh.trans hi) (loc ((same.part _ (ae.trans sub)).mpr a) ae)

omit [LinearOrder J] in
theorem Source.transfer (s : Source T L H C) (ag : Agree T U L M I) (hi : H ⊆ I)
    (same : Union.SameOn T.data U.data C) :
    Source U M H C := by
  rcases s with ⟨j,hj,b⟩ | ⟨W,w,wh,rfl,mt,ct⟩
  · exact .inl ⟨j,hj,by rw [← ag.cell j (hi hj)]; exact b⟩
  have wi := wh.trans hi
  have a := ag.sub w.ideal wi
  refine .inr ⟨W,retained_transfer ag wi w same,wh,(ag.carrier wi).symm,?_,?_⟩
  · intro B b
    rw [← ag.carrier wi] at b
    rw [← a.grade,mt b,same.grade B b]
  · intro B b
    rw [← plan_ext a,ct B b]
    funext t
    exact filter_congr fun x hx => by rw [same.row _ b x hx]

/-- A stage may still be provisional. The pieces and the retained
proper parts, not the whole table, determine its layout. -/
structure Layout (P : Stage J) (f : Fin P.n ↪ X) (T : Diagram ℕ X) (I : Finset ℕ) : Prop where
  data : T.data = place P.p f
  ideal : T.Ideal I
  cover : univ.map f = T.carrier I
  unused : ∀ i ∉ I, T.cell i = ∅ ∧ T.pred i = ∅
  pieces : ∀ i ∈ I, T.data.part (T.cell i) ∧ (T.cell i).card < P.n
  roots : ∀ i ∈ I, T.data.part (T.root i) ∧ Source T (records P f) (T.pred i) (T.root i)
  proper : ∀ E, P.p.part E → E.card < P.n → Source T (records P f) I (E.map f)

namespace Layout
variable (b : Layout P f T I)
include b

theorem empty : T.data.part ∅ := by
  rw [b.data,← map_empty f,place_part]; exact P.laws.empty

theorem parts (i) : T.data.part (T.cell i) := by
  by_cases hi : i ∈ I
  · exact (b.pieces _ hi).1
  rw [(b.unused _ hi).1]; exact b.empty

theorem ready : T.Ready := by
  refine ⟨by rw [b.data]; exact place_closed _ _ P.laws,?_,?_,?_⟩
  · intro i
    have a := b.parts i
    rw [b.data] at a ⊢
    exact place_presented _ _ a
  · intro i
    by_cases hi : i ∈ I
    · exact (b.roots _ hi).1
    rw [Diagram.root,(b.unused _ hi).1,empty_inter]; exact b.empty
  · intro i
    by_cases hi : i ∈ I
    · rcases (b.roots _ hi).2 with c | ⟨Q,hq,qi,eq,mt,_⟩
      · exact .inl c
      exact .inr ⟨Q,hq,qi,eq,mt⟩
    have eq : T.root i = ∅ := by rw [Diagram.root,(b.unused _ hi).1,empty_inter]
    refine .inr ⟨∅,?_,empty_subset _,by rw [eq,T.carrier_empty],?_⟩
    · refine ⟨T.ideal_empty,by rw [T.carrier_empty]; exact b.empty,?_⟩
      intro E _ sub
      rw [T.carrier_empty] at sub
      exact .inr ⟨∅,T.ideal_empty,Subset.refl _,T.carrier_empty.trans (subset_empty.mp sub).symm,
        fun _ _ ae => .inr ⟨∅,T.ideal_empty,Subset.refl _,
          T.carrier_empty.trans (subset_empty.mp (ae.trans sub)).symm⟩⟩
    intro B u
    rw [T.carrier_empty] at u
    rw [subset_empty.mp u,T.grade_empty T.ideal_empty,T.data.empty]

theorem onCells : (records P f).OnCells T := by
  intro i j
  have a := b.parts j
  rw [b.data] at a ⊢
  exact records_legal _ _ _ a

theorem rootRows : Roots T (records P f) I := fun i hi => (b.roots i hi).2

theorem source (e : T.data.part C) (sub : C ⊆ T.carrier I) (lt : C.card < P.n) :
    Source T (records P f) I C := by
  rw [← b.cover] at sub
  obtain ⟨E,_,rfl⟩ := subset_map_iff.mp sub
  rw [b.data,place_part] at e
  rw [card_map] at lt
  exact b.proper E e lt

theorem retained : T.Retained I := by
  have whole : T.data.part (T.carrier I) := by
    rw [← b.cover,b.data,place_part]; exact P.laws.whole
  have locate {E} (e : T.data.part E) (sub : E ⊆ T.carrier I) :
      E = T.carrier I ∨ Source T (records P f) I E := by
    by_cases eq : E = T.carrier I
    · exact .inl eq
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    rw [← b.cover,card_map,card_univ,Fintype.card_fin] at lt
    exact .inr (b.source e sub lt)
  refine ⟨b.ideal,whole,?_⟩
  intro E e sub
  rcases locate e sub with rfl | cell | ⟨Q,q,qi,eq,_⟩
  · refine .inr ⟨I,b.ideal,Subset.refl _,rfl,?_⟩
    intro A a sm
    rcases locate a sm with rfl | src
    · exact .inr ⟨I,b.ideal,Subset.refl _,rfl⟩
    exact src.located
  · exact .inl cell
  exact .inr ⟨Q,q.ideal,qi,eq,fun _ a sm => q.located a (by rwa [eq])⟩

end Layout

end
end VCSimpler.FO.Unsigned.FaceCompletion
