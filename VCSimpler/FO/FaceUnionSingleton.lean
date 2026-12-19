module

public import VCSimpler.FO.FaceBoundaryCover

/-! # The singleton seed for a union of completed faces

The sole occupied cell has index zero and no predecessors. Its data
are the cardinality grade and the constant positive entry one. All
unused cells have the empty presentation.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceBoundary

open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J]

def singletonPos (x : X) : Fin 1 ↪ X :=
  ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩

omit [DecidableEq X] in
theorem singletonPos_apply (x : X) (a : Fin 1) : singletonPos x a = x := rfl

omit [DecidableEq X] in
theorem singletonPos_range (x : X) : univ.map (singletonPos x) = {x} := by
  ext y
  rw [mem_map,mem_singleton]
  exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨0,mem_univ _,h.symm⟩⟩

/-- The ambient version of the empty and singleton base tables. -/
def singletonData (X : Type) [DecidableEq X] : Data X where
  part _ := True
  grade B := B.card
  row B x := if x ∈ B then 1 else 0
  empty := card_empty
  bound _ := le_rfl
  positive hx := by simp [hx]
  le hx := by rw [ite_eq_left hx]; exact card_pos.mpr ⟨_,hx⟩
  outside hx := ite_eq_right hx

def singletonDiagram (x : X) : Diagram ℕ X where
  pred _ := ∅
  irrefl := notMem_empty
  trans := fun _ => empty_subset _
  cell j := if j = 0 then {x} else ∅
  overlap := by
    intro i j ne _
    by_cases h : i = 0
    · subst i
      simp [Ne.symm ne]
    · simp [h]
  data := singletonData X

theorem singleton_pred (x : X) (j : ℕ) : (singletonDiagram x).pred j = ∅ := rfl

theorem singleton_cell (x : X) : (singletonDiagram x).cell 0 = {x} := rfl

theorem singleton_unused (x : X) (j : ℕ) (hj : j ∉ ({0} : Finset ℕ)) :
    (singletonDiagram x).cell j = ∅ ∧ (singletonDiagram x).pred j = ∅ :=
  ⟨ite_eq_right (fun e => hj (mem_singleton.mpr e)),rfl⟩

theorem singleton_ideal (x : X) : (singletonDiagram x).Ideal {0} :=
  fun _ _ => empty_subset _

theorem singleton_carrier (x : X) : (singletonDiagram x).carrier {0} = {x} := by
  simp [Diagram.carrier,singleton_cell]

theorem singleton_cover (x : X) :
    univ.map (singletonPos x) = (singletonDiagram x).carrier {0} :=
  (singletonPos_range x).trans (singleton_carrier x).symm

private theorem singleton_root (x : X) (j : ℕ) : (singletonDiagram x).root j = ∅ := by
  rw [Diagram.root,singleton_pred,Diagram.carrier_empty,inter_empty]

theorem singleton_admissible (x : X) :
    Admissible (enumerate (singletonDiagram x).data (singletonPos x)) :=
  (admissible_singleton_iff _).mpr ⟨trivial,trivial⟩

private theorem singleton_retained_empty (x : X) : (singletonDiagram x).Retained ∅ := by
  let T := singletonDiagram x
  refine ⟨T.ideal_empty,trivial,?_⟩
  intro E _ sub
  rw [Diagram.carrier_empty] at sub
  refine .inr ⟨∅,T.ideal_empty,Subset.refl _,T.carrier_empty.trans (subset_empty.mp sub).symm,?_⟩
  intro A _ ae
  exact .inr ⟨∅,T.ideal_empty,Subset.refl _,T.carrier_empty.trans (subset_empty.mp (ae.trans sub)).symm⟩

theorem singleton_ready (x : X) : (singletonDiagram x).Ready := by
  let T := singletonDiagram x
  refine ⟨fun _ _ _ _ => trivial,?_,fun _ => trivial,?_⟩
  · intro j
    by_cases h : j = 0
    · subst j
      exact ⟨1,singletonPos x,singletonPos_range x,(singleton_admissible x).laws⟩
    let e : Fin 0 ↪ X := ⟨Fin.elim0,fun a => Fin.elim0 a⟩
    rw [(singleton_unused x j (fun mem => h (mem_singleton.mp mem))).1]
    exact ⟨0,e,by simp,((admissible_empty_iff _).mpr trivial).laws⟩
  · intro j
    exact .inr ⟨∅,singleton_retained_empty x,empty_subset _,
      T.carrier_empty.trans (singleton_root x j).symm,T.matches_empty⟩

private theorem singleton_change {B W : Finset X} (sub : W ⊆ B) :
    Change (singletonData X).part (singletonData X).grade B W := by
  refine ⟨sub,fun A E _ _ ae eq fixed => ?_⟩
  have same : B ∩ A = B ∩ E := eq_of_subset_of_card_le (inter_subset_inter_left ae) eq.ge
  refine Finset.Subset.antisymm (inter_subset_inter_right sub) ?_
  rw [← same,← fixed]
  exact inter_subset_inter_left ae

/-- At most one point can be present in a cell, so grade one suffices
for every nonempty trace of every round. -/
theorem singleton_onCells (x : X) (l : Fin 1 → Mark J) :
    (labels l (singletonPos x)).OnCells (singletonDiagram x) := by
  intro i j
  let C := (singletonDiagram x).cell j
  let f := singletonPos x
  let B := (mask l i).map f ∩ C
  let r := fun t => (seq l i t).map f ∩ C
  have low (t) (ht : t ≤ 1) : r t = B := by simp only [r,B,seq_full l i t ht]
  have nested (t) : r (t+1) ⊆ r t :=
    inter_subset_inter_right (map_subset_map.mpr (anti l i (Nat.le_succ t)))
  have bound : B.card ≤ 1 := by
    apply (card_le_card (show B ⊆ (mask l i).map f from inter_subset_left)).trans
    rw [card_map]
    simpa using card_le_univ (mask l i)
  change Legal (singletonData X).part (singletonData X).grade (singletonData X).cuts B r
  refine ⟨low,nested,.inr (fun t ht => low t (ht.trans bound)),?_,fun t _ => singleton_change (nested t)⟩
  change Change _ _ B (r B.card)
  rw [low _ bound]
  exact Change.refl _

theorem singleton_completed (x : X) (l : Fin 1 → Mark J) :
    Completed (singletonDiagram x) (labels l (singletonPos x)) {0} := by
  have h := singleton_ready x
  have legal := singleton_onCells x l
  have hi := singleton_ideal x
  have roots := roots_internal h legal (I := {0}) (fun j _ => .inl (singleton_root x j))
  have sub {B} (b : B ⊆ (singletonDiagram x).carrier {0}) : B ⊆ (singletonDiagram x).cell 0 := by
    rwa [singleton_cell,← singleton_carrier]
  have zero : 0 ∈ ({0} : Finset ℕ) := mem_singleton_self _
  refine ⟨⟨hi,trivial,fun _ _ b => .inl ⟨0,zero,sub b⟩⟩,?_,?_,
    ⟨1,singletonPos x,singleton_cover x,singleton_admissible x⟩,
    fun _ _ b => .inl ⟨0,zero,sub b.1⟩,roots,fun j _ i => legal i j⟩
  · exact fun _ b => h.coherent.grade_cell hi zero (sub b)
  · exact fun B b => (valid_plan h legal hi roots B b).atCell h.coherent hi zero (sub b)

/-- The generator at label i leaves at time one. -/
theorem singleton_seed (x : X) (i : J) :
    let T := singletonDiagram x
    let L := labels (fun _ : Fin 1 => some (i,1)) (singletonPos x)
    T.Ready ∧ L.OnCells T ∧ Completed T L {0} :=
  ⟨singleton_ready x,singleton_onCells x _,singleton_completed x _⟩

end
end VCSimpler.FO.Unsigned.FaceBoundary
