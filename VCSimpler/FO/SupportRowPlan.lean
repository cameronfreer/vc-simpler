module

public import VCSimpler.FO.SupportRowInactive

/-! # One simultaneous choice of rows on all finite ideals
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.SupportRow
open Finset UnsignedCode SupportGrade
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {p : Data X} {r s u : ℕ → Finset X} {k t : ℕ}


variable {J : Type} {L : Records X J} {R : Family ι X}


theorem inactive_max (h : D.Coherent) (hi : D.Ideal I) (ne : D.core I B ≠ I) :
    ∃ j, MaximalIn D I j ∧ D.d B j = D.a B j := by
  suffices alt : D.core I B = I ∨ ∃ j, MaximalIn D I j ∧ D.d B j = D.a B j from
    alt.resolve_left ne
  refine D.ideal_induction (motive := fun P =>
    D.core I B = P ∨ ∃ j, MaximalIn D P j ∧ D.d B j = D.a B j)
    (D.ideal_core I B) hi (D.core_sub hi B) (.inl rfl) ?_
  intro P j hp cp out _ pi _
  refine .inr ⟨j,⟨mem_insert_self _ _,by rwa [erase_insert out]⟩,?_⟩
  exact ((h.a_le_d B j).eq_or_lt.resolve_right fun lt => out (cp (D.active_sub_core I B
    (D.mem_active.mpr ⟨pi (mem_insert_self _ _),lt⟩)))).symm

theorem exists_good (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I)
    (pr : Prior D L R I) (roots : ∀ j ∈ I, RootRows D R j) (b : B ⊆ D.carrier I) :
    ∃ r, Good D L R I B r := by
  by_cases full : D.core I B = I
  · by_cases early : ∃ z, Early D L I B z
    · exact core_early h.coherent hi full l pr early.choose_spec
    rcases h.coherent.core_cases hi full with ⟨j,hj,eq,tie⟩ | small
    · exact core_principal h hi pr b full early (roots j hj) eq tie
    exact core_constant hi full early small
  obtain ⟨j,mx,e⟩ := inactive_max h.coherent hi full
  have step := inactive (R := R) (B := B) h l mx.2 (notMem_erase _ _) (erase_pre hi mx.1)
  rw [insert_erase mx.1] at step
  exact step pr (roots j mx.1) b e

theorem Good.transfer {S : Family ι X} (g : Good D L R I B r)
    (same : ∀ Q, D.Ideal Q → Q ⊂ I → R Q = S Q) : Good D L S I B r := by
  refine { g with prior := ?_ }
  intro Q hq lt
  rw [← same Q hq lt]
  exact g.prior Q hq lt

/-- A fixed choice on each mask depending on the previously computed
rows of proper subideals. No validity proofs are inputs to the choice. -/
def plan (D : Diagram ι X) (L : Records X J) (I : Finset ι) (B : Finset X) : Seq X :=
  Classical.epsilon (Good D L
    (fun Q => if _lt : Q.card < I.card then plan D L Q else fun _ _ => ∅) I B)
termination_by I.card

theorem plan_eq (D : Diagram ι X) (L : Records X J) (I : Finset ι) (B : Finset X) :
    plan D L I B = Classical.epsilon (Good D L (plan D L) I B) := by
  conv_lhs => rw [plan]
  congr 1
  funext r
  apply propext
  constructor <;> intro g <;> apply g.transfer <;> intro Q _ lt <;> rw [dite_eq_left (card_lt_card lt)]

/-- Each completed root is checked only against an earlier ideal, strictly
smaller than any ideal on which this theorem is used. -/
def Roots (D : Diagram ι X) (L : Records X J) (I : Finset ι) : Prop :=
  ∀ j ∈ I, RootRows D (plan D L) j

theorem Roots.sub (roots : Roots D L I) (qi : Q ⊆ I) : Roots D L Q :=
  fun j jq => roots j (qi jq)

theorem valid_plan (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I) (roots : Roots D L I) :
    Valid D L (plan D L) I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have pr : Prior D L (plan D L) I :=
      fun Q hq lt => ih Q lt hq (roots.sub lt.1)
    intro B b
    rw [plan_eq]
    exact Classical.epsilon_spec (exists_good h l hi pr roots b)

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
