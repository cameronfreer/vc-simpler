module

public import VCSimpler.FO.AuxiliaryAgeSplit
public import VCSimpler.FO.AuxiliaryComparison

/-! # Marked balls with empty limiting projections

At stage n copy the current path through Lean level n at threshold n+1.
A child of the copy determines the next ball. Its projection to level zero
misses the first n+1 roots in the enumeration.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language Remarking
open Clone Comparison Restriction

variable {M : Type} [lang.Structure M] {n : ℕ}

private theorem copied_parent {R : Type} (P : Clone.Finite.Parameters M n)
    {a : R → M} {w : Fin (n+1) → M} (cw : Copied P a w) (i : ℕ) (hi : i < n) :
    Parent i (w ⟨i+1,by omega⟩) (w ⟨i,by omega⟩) := by
  let _ := Clone.Finite.model P
  let x : Carrier R n := .inr ⟨i+1,by omega⟩
  let y : Carrier R n := .inr ⟨i,by omega⟩
  have same := eq_diagram (h := n+1) rfl cw
  have eq := Restriction.parent_iff (n+1) (Sum.elim a w) i x y
  rw [← same,Restriction.parent_iff] at eq
  have par := (Clone.Finite.path (P := P)).parent i hi
  simp only [copy,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)] at par
  exact (eq.mp ⟨by omega,par⟩).2

/-- The path for the next stage may change at every level. Its penultimate
node is still in the preceding ball, and each listed root has similarity
strictly below the next threshold to its first node. -/
theorem nextPath (A : Laws M) (roots : Fin (n+1) → M) (hr : ∀ j, Node 0 (roots j))
    {z : ℕ → M} (hz : Path n z) :
    ∃ y, Path (n+1) y ∧ Similarity n (y n) (z n) (A.order.value (n+1)) ∧
      ∀ j, ∃ t, Similarity 0 (y 0) (roots j) t ∧ Below t (A.order.value (n+2)) := by
  let d := A.order.value (n+1)
  let P : Clone.Finite.Parameters M n := ⟨z,d⟩
  choose u hu using fun j => (cut_exists A.nodes (hz.node 0 (Nat.zero_le n)) (hr j) d).exists
  let S := Set.range roots ∪ Set.range u
  have fin : S.Finite := (Set.finite_range roots).union (Set.finite_range u)
  have keep (x : S) : Retained (n+1) x.val := by
    rcases x with ⟨_,⟨j,rfl⟩ | ⟨j,rfl⟩⟩
    · exact .inr (.inl ⟨0,Nat.succ_pos _,hr j⟩)
    · exact .inl ((hu j).typed A.nodes (hz.node _ (Nat.zero_le _)) (A.order.value_mem _)).2
  have floor (t) (ht : Threshold 0 t) : ¬ Below d t := by
    rw [(A.order.threshold_iff _ _).mp ht]
    exact fun b => Nat.not_lt_zero _ ((A.order.value_lt_iff _ _).mp b)
  obtain ⟨w,cw,sw⟩ := copy_over P (a := (Subtype.val : S → M)) A hz
    (A.order.value_mem _) floor (by rw [Subtype.range_val]; exact fin)
    Subtype.val_injective keep
  let last : Fin (n+1) := ⟨n,Nat.lt_succ_self _⟩
  obtain ⟨v,hv⟩ := AgeProof.children A n (w last)
    (A.nodes.similarity_typed _ _ _ _ (sw last)).1
  let y := fun i => if h : i ≤ n then w ⟨i,Nat.lt_succ_of_le h⟩ else v
  have eq (i) (hi : i ≤ n) : y i = w ⟨i,Nat.lt_succ_of_le hi⟩ := dite_eq_left hi
  refine ⟨y,⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ n
    · rw [eq i h]
      exact (A.nodes.similarity_typed _ _ _ _ (sw ⟨i,Nat.lt_succ_of_le h⟩)).1
    · obtain rfl : i = n+1 := by omega
      rw [show y (n+1) = v from dite_eq_right h]
      exact (A.nodes.parent_typed _ _ _ hv).1
  · intro i hi
    rw [eq i (by omega)]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
    · rw [show y (i+1) = v from dite_eq_right (by omega)]
      exact hv
    · rw [eq _ lt]
      exact copied_parent P cw i lt
  · rw [eq n le_rfl]
    exact sw last
  · intro j
    rw [eq _ (Nat.zero_le _)]
    refine ⟨u j,?_,?_⟩
    · exact (cw.similarity P 0 ⟨_,.inl (Set.mem_range_self j)⟩
        ⟨_,.inr (Set.mem_range_self j)⟩).mpr (hu j)
    · have lt : Below d (A.order.value (n+2)) := (A.order.value_lt_iff _ _).mpr (by omega)
      have cap {x t} (h : Cut 0 (z 0) d x t) : Below t (A.order.value (n+2)) := by
        cases h with
        | low _ b => exact A.order.trans _ _ _ b lt
        | _ => exact lt
      exact cap (hu j)

/-- Each row is a finite path. The diagonal nodes center the successive
balls, but the rows need not extend one another as paths. -/
structure Schedule (A : Laws M) (z : ℕ → ℕ → M) : Prop where
  path : ∀ n, Path n (z n)
  copy : ∀ n, Similarity n (z (n+1) n) (z n n) (A.order.value (n+1))
  avoids : ∀ x, Node 0 x → ∃ n t, Similarity 0 (z (n+1) 0) x t ∧ Below t (A.order.value (n+2))

theorem exists_schedule [Countable M] (A : Laws M) : ∃ z, Schedule A z := by
  obtain ⟨x,hx⟩ := A.marks.nonempty 0
  have root := A.marks.typed _ _ hx
  let _ : Nonempty {x : M // Node 0 x} := ⟨⟨x,root⟩⟩
  obtain ⟨r,onto⟩ := exists_surjective_nat {x : M // Node 0 x}
  let State (n : ℕ) := {z : ℕ → M // Path n z}
  let init : State 0 := ⟨fun _ => x,⟨fun i hi => by
    obtain rfl : i = 0 := by omega
    exact root,fun i hi => by omega⟩⟩
  have step (n : ℕ) (b : State n) := nextPath A
    (fun j : Fin (n+1) => (r j.val).val) (fun j => (r j.val).property) b.property
  let seq : ∀ n, State n := Nat.rec (motive := State) init
    (fun n b => ⟨(step n b).choose,(step n b).choose_spec.1⟩)
  refine ⟨fun n => (seq n).val,fun n => (seq n).property,
    fun n => (step n (seq n)).choose_spec.2.1,?_⟩
  intro y hy
  obtain ⟨n,hn⟩ := onto ⟨y,hy⟩
  refine ⟨n,?_⟩
  have h := (step n (seq n)).choose_spec.2.2 ⟨n,Nat.lt_succ_self n⟩
  change ∃ t, Similarity 0 ((seq (n+1)).val 0) (r n).val t ∧ Below t (A.order.value (n+2)) at h
  rw [hn] at h
  exact h

variable {A : Laws M} {z : ℕ → ℕ → M}

def balls (A : Laws M) (z : ℕ → ℕ → M) (n : ℕ) (x : M) : Prop :=
  Node n x ∧ Close A.order n (z n n) x

theorem Schedule.center (s : Schedule A z) (n : ℕ) : balls A z n (z n n) :=
  ⟨(s.path n).node _ le_rfl,.inl rfl⟩

theorem Schedule.valid (s : Schedule A z) : Valid A.order (balls A z) := by
  refine ⟨fun _ _ h => h.1,fun n => ⟨_,s.center n⟩,?_,?_⟩
  · intro n x y hx
    exact ⟨fun hy => ⟨hy.1,(hx.2.symm A.nodes).trans hy.2 A.nodes⟩,
      fun hy => ⟨hy.1,hx.2.trans hy.2 A.nodes⟩⟩
  · intro n x y hx par
    have old : Close A.order n (z n n) (z (n+1) n) :=
      .inr ⟨_,A.nodes.symm _ _ _ _ (s.copy n),.inl rfl⟩
    refine ⟨(A.nodes.parent_typed _ _ _ par).2,old.trans ?_ A.nodes⟩
    rcases hx.2.parent_strict A.nodes ((s.path (n+1)).parent n (Nat.lt_succ_self _)) par with eq | ⟨t,h,lt⟩
    · exact .inl eq
    · exact .inr ⟨t,h,.inr lt⟩

open Construction.Paint

theorem Schedule.noNear (s : Schedule A z) (L : @Laws M (model (balls A z))) (i : ℕ) :
    ¬ @NearLevel M (model (balls A z)) i := by
  let C := balls A z
  have nd (n j : ℕ) (hj : j ≤ n) : @Node M (model C) j (z n j) :=
    (Construction.Paint.sort C (.nodes j) _).mpr ((s.path n).node _ hj)
  have par (n j : ℕ) (hj : j < n) : @Parent M (model C) j (z n (j+1)) (z n j) :=
    (s.path n).parent j hj
  have mark (n : ℕ) : @Marked M (model C) n (z n n) := (marked C _ _).mpr (s.center n)
  have avoid (x) (hx : @Node M (model C) 0 x) :
      ∃ n t, @Similarity M (model C) 0 (z (n+1) 0) x t ∧
        @Below M (model C) t (@OrderLaws.value M (model C) (Repaint.newOrd L) (n+2)) := by
    obtain ⟨n,t,sim,lt⟩ := s.avoids x ((Construction.Paint.sort C (.nodes 0) _).mp hx)
    refine ⟨n,t,sim,?_⟩
    rw [Repaint.same (l := A) L]
    exact lt
  let _ := model C
  have anc (n j : ℕ) (hj : j ≤ n) : Ancestor 0 (z n 0) j (z n j) := by
    induction j with
    | zero => exact .refl (nd n 0 hj)
    | succ j ih => exact (ih (by omega)).step (par n j hj)
  intro h
  obtain ⟨x,hx⟩ := nearLevels_initial L.nodes L.marks (Nat.zero_le _) h
  obtain ⟨n,t,sim,lt⟩ := avoid x hx.node
  have proj : Projected 0 (n+1) (z (n+1) 0) :=
    ⟨_,mark _,anc _ _ le_rfl⟩
  exact proj.similarity_ge (hx (n+1) (Nat.zero_le _)) L.order L.nodes L.marks sim lt

/-- The three invariants of the intended prime model. -/
def Candidate (M : Type) [lang.Structure M] : Prop :=
  ∃ L : Laws M, L.order.Cofinal ∧ (∀ x : M, ∃ s, InSort s x) ∧ ∀ i, ¬ NearLevel M i

theorem repaint [Countable M] (A : Laws M) (co : A.order.Cofinal)
    (named : ∀ x : M, ∃ s, InSort s x) :
    ∃ z, Schedule A z ∧ @Candidate M (model (balls A z)) := by
  obtain ⟨z,s⟩ := exists_schedule A
  have L := AgeProof.painted A s.valid
  exact ⟨z,s,L,Repaint.cofinal (l := A) L co,
    fun x => (named x).imp fun a h => (Construction.Paint.sort _ _ _).mpr h,s.noNear L⟩

theorem exists_auxiliary :
    ∃ _ : lang.Structure ℕ, ∃ L : Laws ℕ, L.order.Cofinal ∧
      (∀ x : ℕ, ∃ s, InSort s x) ∧ ∀ i, ¬ NearLevel ℕ i := by
  obtain ⟨I,L,c,named⟩ := cofinal_model_named
  obtain ⟨z,_,h⟩ := repaint L c named
  exact ⟨_,h⟩


end VCSimpler.FO.Auxiliary.PrimeModel
