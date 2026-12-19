module

public import VCSimpler.FO.SupportRowRounds
public import VCSimpler.FO.UnsignedCompletion

/-! # Boundary hypotheses on previously completed proper faces -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds Completion
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n : ℕ} {T : Diagram ℕ X}
  {I : Finset ℕ} {f : Fin n ↪ X} {l : Fin n → Mark J} {C B : Finset X}

def labels (l : Fin n → Mark J) (f : Fin n ↪ X) : Records X J where
  mask i := (mask l i).map f
  cut i t := (seq l i t).map f
  unique := by
    intro C i j e a b
    let U := univ.filter fun x => f x ∈ C
    have hit (B : Finset (Fin n)) : B.map f ∩ C = (B ∩ U).map f := by
      ext x
      simp only [mem_inter,mem_map,U,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨y,h,rfl⟩,hc⟩; exact ⟨y,⟨h,hc⟩,rfl⟩
      · rintro ⟨y,⟨h,hc⟩,rfl⟩; exact ⟨⟨y,h,rfl⟩,hc⟩
    simp only [hit] at e a b
    exact (rounds l).unique (C := U) (map_injective f e)
      (a.imp fun t h => fun eq => h (congrArg (Finset.map f) eq))
      (b.imp fun t h => fun eq => h (congrArg (Finset.map f) eq))


/-- A retained proper part is internal to a piece or an earlier completed
ideal. Only previously computed ideals enter the row comparison. -/
def Old (T : Diagram ℕ X) (L : Records X J) (I : Finset ℕ) (C : Finset X) : Prop :=
  (∃ j ∈ I, C ⊆ T.cell j) ∨
    ∃ H, T.Retained H ∧ H ⊆ I ∧ T.carrier H = C ∧ T.Matches H ∧
      ∀ B ⊆ C, plan T L H B = T.data.cuts B

structure Pieces (T : Diagram ℕ X) (I : Finset ℕ) (f : Fin n ↪ X) (l : Fin n → Mark J) : Prop where
  ready : T.Ready
  ideal : T.Ideal I
  cover : univ.map f = T.carrier I
  whole : T.data.part (T.carrier I)
  small : ∀ i ∈ I, (T.cell i).card < n
  unused : ∀ i ∉ I, T.cell i = ∅ ∧ T.pred i = ∅
  legal : (labels l f).OnCells T
  roots : Roots T (labels l f) I
  old : ∀ C, T.data.part C → C ⊂ T.carrier I → Old T (labels l f) I C
  admitted : ∀ C, T.data.part C → C ⊂ T.carrier I →
    ∃ m, ∃ e : Fin m ↪ X, C ⊆ univ.map e ∧ univ.map e ⊂ T.carrier I ∧
      Admissible (enumerate T.data e)

namespace Pieces
variable (b : Pieces T I f l)
include b

theorem retained : T.Retained I := by
  refine ⟨b.ideal,b.whole,?_⟩
  intro E e sub
  by_cases eq : E = T.carrier I
  · subst E
    refine .inr ⟨I,b.ideal,Subset.refl _,rfl,?_⟩
    intro A a sm
    by_cases same : A = T.carrier I
    · exact .inr ⟨I,b.ideal,Subset.refl _,same.symm⟩
    rcases b.old A a (Finset.ssubset_iff_subset_ne.mpr ⟨sm,same⟩) with cell | ⟨Q,q,qi,hit,_⟩
    · exact .inl cell
    exact .inr ⟨Q,q.ideal,qi,hit⟩
  rcases b.old E e (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩) with cell | ⟨Q,q,qi,hit,_⟩
  · exact .inl cell
  exact .inr ⟨Q,q.ideal,qi,hit,fun _ a sm => q.located a (by rwa [hit])⟩

theorem agreed (src : Old T (labels l f) I C) (sub : B ⊆ C) :
    T.grade I B = T.data.grade B ∧ plan T (labels l f) I B = T.data.cuts B := by
  have v := valid_plan b.ready b.legal b.ideal b.roots
  rcases src with ⟨j,hj,small⟩ | ⟨V,hv,vi,rfl,mt,ct⟩
  · have bj := sub.trans small
    exact ⟨b.ready.coherent.grade_cell b.ideal hj bj,
      (v B (bj.trans (T.cell_sub hj))).atCell b.ready.coherent b.ideal hj bj⟩
  exact ⟨(T.grade_of_subset hv.ideal b.ideal vi sub).trans (mt sub),
    (v.within (prior_plan b.ready b.legal b.roots) b.ideal hv.ideal vi sub).trans (ct _ sub)⟩

theorem proper_enum {m : ℕ} (e : Fin m ↪ X) (a : T.data.part (univ.map e))
    (small : univ.map e ⊂ T.carrier I) : Admissible (enumerate T.data e) := by
  obtain ⟨d,g,sub,_,adm⟩ := b.admitted _ a small
  obtain ⟨u,eq⟩ := Atlas.factor sub
  have part : (enumerate T.data g).part (univ.map u) := by
    change T.data.part ((univ.map u).map g)
    rw [map_map,eq]; exact a
  have nest : enumerate T.data (u.trans g) = (enumerate T.data g).pullback u := by
    simp only [enumerate,Data.pullback,map_map]; rfl
  rw [← eq,nest]
  exact adm.of_embedding (Embedding.pullback _ u part)

end Pieces

end
end VCSimpler.FO.Unsigned.FaceBoundary
