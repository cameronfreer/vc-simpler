module

public import VCSimpler.FO.FaceTransportCore

/-! # One simultaneous choice of rows on all finite ideals
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade FaceTransport
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


variable {J : Type} {L : Records X J} {R : Family ι X}


theorem exists_good (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I)
    (pr : Prior D L R I) (roots : ∀ j ∈ I, RootRows D R j) (b : B ⊆ D.carrier I) :
    ∃ r, Good D L R I B r := by
  obtain ⟨r,g,_⟩ := base_exists h l hi pr roots b
  exact ⟨r,g⟩

theorem Good.transfer {S : Family ι X} (g : Good D L R I B r)
    (same : ∀ Q, D.Ideal Q → Q ⊂ I → R Q = S Q) : Good D L S I B r := by
  refine { g with prior := ?_ }
  intro Q hq lt
  rw [← same Q hq lt]
  exact g.prior Q hq lt

/-- Choose a witness to both the block laws and the canonical rules on
the active core. Only strict subideals are consulted. Uniqueness on the
carrier is proved in FaceTransportCompare. -/
def plan (D : Diagram ι X) (L : Records X J) (I : Finset ι) (B : Finset X) : Seq X :=
  let R := fun Q : Finset ι =>
    if _lt : Q.card < I.card then plan D L Q else fun _ _ => ∅
  Classical.epsilon fun r => Good D L R I B r ∧ Base D L R I B r
termination_by I.card

theorem plan_eq (D : Diagram ι X) (L : Records X J) (I : Finset ι) (B : Finset X)
    (hi : D.Ideal I) :
    plan D L I B = Classical.epsilon fun r =>
      Good D L (plan D L) I B r ∧ Base D L (plan D L) I B r := by
  conv_lhs => rw [plan]
  apply congrArg (@Classical.epsilon (Seq X) _)
  funext r
  apply propext
  constructor <;> rintro ⟨g,c⟩ <;>
    refine ⟨g.transfer ?_,c.transfer hi ?_⟩ <;>
    intro Q _ lt <;> rw [dite_eq_left (card_lt_card lt)]

/-- Each completed root is checked only against an earlier ideal, strictly
smaller than any ideal on which this theorem is used. -/
def Roots (D : Diagram ι X) (L : Records X J) (I : Finset ι) : Prop :=
  ∀ j ∈ I, RootRows D (plan D L) j

theorem Roots.sub (roots : Roots D L I) (qi : Q ⊆ I) : Roots D L Q :=
  fun j jq => roots j (qi jq)

theorem plan_spec (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I)
    (roots : Roots D L I) (b : B ⊆ D.carrier I) :
    Good D L (plan D L) I B (plan D L I B) ∧ Base D L (plan D L) I B (plan D L I B) := by
  induction I using Finset.strongInductionOn generalizing B with
  | _ I ih =>
    have pr : Prior D L (plan D L) I := fun Q hq lt _ b =>
      (ih Q lt hq (roots.sub lt.1) b).1
    rw [plan_eq D L I B hi]
    exact Classical.epsilon_spec (base_exists h l hi pr roots b)

theorem valid_plan (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I) (roots : Roots D L I) :
    Valid D L (plan D L) I :=
  fun _ b => (plan_spec h l hi roots b).1

theorem prior_plan (h : D.Ready) (l : L.OnCells D) (roots : Roots D L I) :
    Prior D L (plan D L) I :=
  fun _ hq lt => valid_plan h l hq (roots.sub lt.1)

/-- Empty roots need no preassigned row. This also covers the initial
cell of a diagram all of whose nonempty roots are internal. -/
theorem roots_internal (h : D.Ready) (l : L.OnCells D)
    (internal : ∀ j ∈ I, D.root j = ∅ ∨ ∃ i ∈ D.pred j, D.root j ⊆ D.cell i) :
    Roots D L I := by
  intro j hj
  rcases internal j hj with empty | small
  · rcases h.source j with src | ⟨Q,hq,qp,cq,mq⟩
    · exact .inl src
    refine .inr ⟨∅,?_,empty_subset _,by rw [D.carrier_empty,empty],?_,?_⟩
    · have part := h.roots j
      rw [empty] at part
      refine ⟨D.ideal_empty,by rwa [D.carrier_empty],?_⟩
      intro E _ sub
      rw [D.carrier_empty] at sub
      refine .inr ⟨∅,D.ideal_empty,Subset.refl _,?_,?_⟩
      · exact D.carrier_empty.trans (subset_empty.mp sub).symm
      intro A _ ae
      exact .inr ⟨∅,D.ideal_empty,Subset.refl _,
        D.carrier_empty.trans (subset_empty.mp (ae.trans sub)).symm⟩
    · intro U u
      rw [D.carrier_empty] at u
      rw [subset_empty.mp u,D.grade_empty D.ideal_empty,D.data.empty]
    intro U u
    rw [empty] at u
    have v := valid_plan h l D.ideal_empty (fun _ hj => (notMem_empty _ hj).elim)
    have g := v U (by rwa [D.carrier_empty])
    funext t
    exact Subset.antisymm ((g.sub t).trans (u.trans (empty_subset _)))
      ((filter_subset _ _).trans (u.trans (empty_subset _)))
  exact .inl small

end
end VCSimpler.FO.Unsigned.SupportRow
