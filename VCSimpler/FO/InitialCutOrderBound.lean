module

public import VCSimpler.FO.LabelReadSuitable
public import VCSimpler.FO.InitialCutLocality

/-! # The order part of a stable generated end

After suitability, a successor diagram adds only its new top level and
the next threshold. In particular the order entries of all sufficiently
late diagrams are bounded by their last named threshold.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Survival FiniteClosure InitialCut

variable {M α : Type} [lang.Structure M] {A : Laws M} {p : ℕ → M}
  {i j : ℕ} {a : α → M}

/-- The last named constant is allowed as a value. -/
def OrderBound (A : Laws M) (p : ℕ → M) (i : ℕ) (a : α → M) : Prop :=
  ∀ x ∈ generated p i a, InOrder x → ¬ Below (A.order.value (i+1)) x

variable [DecidableEq M] {F : Finset (Run p)}

namespace Suitable

variable (s : Suitable A p i a F)
include s

/-- At a stable step the new node has its parent in the old cut, there is
no new pair of nodes, and all new weights are the zeroth threshold. -/
theorem generated_step (hp : MarkedPath p) {x : M} (hx : x ∈ generated p (i+1) a) :
    x ∈ generated p i a ∨ At (i+1) x ∨ Threshold (i+2) x := by
  let E : Set M := {y | y ∈ generated p (i+1) a ∧
    (y ∈ generated p i a ∨ At (i+1) y ∨ Threshold (i+2) y)}
  have t := s.cuts (i+1) (Nat.le_succ i)
  have low {j : ℕ} {y : M} (hj : j < i+1) (hy : y ∈ E) (v : At j y) :
      y ∈ generated p i a := by
    rcases hy.2 with old | top | th
    · exact old
    · exact (hj.ne (v.unique top A)).elim
    · exact (v.not_order A (A.order.threshold_mem _ _ th)).elim
  have cl : ClosedThrough (i+2) E := by
    constructor
    · intro j hj y hy z par
      have nd := (A.nodes.parent_typed _ _ _ par).1
      refine ⟨t.closed.parent j hj y hy.1 z par,.inl ?_⟩
      by_cases h : j+1 < i+1
      · exact s.cut.closed.parent j h y (low h hy (.inl nd)) z par
      have : j = i := by omega
      subst j
      obtain rfl := t.node y hy.1 nd
      have eq := (A.nodes.parent i _ nd).unique par (hp.parent i)
      exact eq.symm ▸ s.cut.path i le_rfl
    · intro n nz hn z hz v hv y tr
      obtain ⟨_,nd,_,input,out⟩ := (A.maps n).typed _ _ _ tr
      have sub : Set.range v ⊆ generated p i a := Set.range_subset_iff.mpr fun k =>
        low (j := n-1) (by have := NeZero.ne n; omega)
          (hv (Set.mem_range_self k)) (.inr (input.2.1 k))
      intro u hu
      refine ⟨t.closed.transfer n hn z hz.1 v (fun _ h => (hv h).1) y tr hu,?_⟩
      by_cases h : n < i+1
      · exact .inl (s.cut.closed.transfer n h z (low h hz (.inl nd)) v sub y tr hu)
      obtain rfl : n = i+1 := by omega
      obtain ⟨k,rfl⟩ := hu
      refine .inr (.inl ?_)
      rcases out with rfl | listed
      · exact .inl nd
      · exact .inr (listed.2.1 k)
    · intro j hj y th
      refine ⟨t.closed.threshold j hj y th,?_⟩
      rcases hj.eq_or_lt with rfl | lt
      · exact .inr (.inr th)
      · exact .inl (s.cut.closed.threshold j (Nat.le_of_lt_succ lt) y th)
    · intro j hj y hy z hz u sim
      obtain ⟨ny,nz,ne,_⟩ := A.nodes.similarity_typed _ _ _ _ sim
      refine ⟨t.closed.similarity j hj y hy.1 z hz.1 u sim,.inl ?_⟩
      by_cases h : j < i+1
      · exact s.cut.closed.similarity j h y (low h hy (.inl ny)) z (low h hz (.inl nz)) u sim
      obtain rfl : j = i+1 := by omega
      exact (ne ((t.node y hy.1 ny).trans (t.node z hz.1 nz).symm)).elim
    · intro j hj y hy z hz u w
      obtain ⟨vy,vz,_,_⟩ := A.weights.typed _ _ _ _ w
      refine ⟨t.closed.weight j hj y hy.1 z hz.1 u w,.inl ?_⟩
      by_cases h : j < i+1
      · exact s.cut.closed.weight j h y (low h hy (.inr vy)) z (low h hz (.inr vz)) u w
      obtain rfl : j = i+1 := by omega
      obtain ⟨st⟩ := s.stable (i+1) (Nat.le_succ i)
      exact s.cut.closed.threshold 0 (Nat.zero_le _) u
        (st.light y ((t.vertices y vy).mp hy.1) z ((t.vertices z vz).mp hz.1) u w)
  have seedSub : insert (p (i+1)) (seed a) ⊆ E := by
    rintro _ (rfl | ⟨⟨k,rfl⟩,named⟩)
    · exact ⟨last_mem _ _ _,.inr (.inl (.inl (hp.near A.marks _).node))⟩
    · exact ⟨coord_mem _ _ _ k named,.inl (coord_mem _ _ _ k named)⟩
  exact (carrier_least cl seedSub hx).2

/-- All later order entries already belong to the first diagram or are
newly named constants. -/
theorem order_later (hp : MarkedPath p) (le : i ≤ j) {x : M}
    (hx : x ∈ generated p j a) (ox : InOrder x) :
    x ∈ generated p i a ∨ ∃ k ≤ j+1, Threshold k x := by
  induction j, le using Nat.le_induction with
  | base => exact .inl hx
  | succ j hj ih =>
    rcases (s.later hj).generated_step hp hx with old | top | th
    · rcases ih old with mem | ⟨k,hk,t⟩
      · exact .inl mem
      · exact .inr ⟨k,Nat.le_succ_of_le hk,t⟩
    · exact (top.not_order A ox).elim
    · exact .inr ⟨_,le_rfl,th⟩

theorem eventually_orderBound (co : A.order.Cofinal) (hp : MarkedPath p) :
    ∃ k ≥ i, ∀ j ≥ k, OrderBound A p j a := by
  have bound (x : M) : ∃ n, InOrder x → ¬ Below (A.order.value n) x := by
    by_cases h : InOrder x
    · obtain ⟨n,hn⟩ := co x h
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun o => (h o).elim⟩
  choose f hf using bound
  obtain ⟨n,hn⟩ := (s.cut.fin.image f).bddAbove
  refine ⟨max i n,le_max_left _ _,?_⟩
  intro j hj x hx ox gt
  rcases s.order_later hp ((le_max_left _ _).trans hj) hx ox with old | ⟨k,hk,t⟩
  · have le : f x ≤ n := hn (Set.mem_image_of_mem f old)
    exact hf x ox (A.order.trans _ _ _ ((A.order.value_lt_iff _ _).mpr (by omega)) gt)
  · rw [(A.order.threshold_iff _ _).mp t] at gt
    exact hk.not_gt ((A.order.value_lt_iff _ _).mp gt)

end Suitable

/-- Choose the finite family before choosing any sufficiently large height. -/
theorem eventually_suitable_orderBound [Finite α] [DecidableEq (Point A p)]
    (co : A.order.Cofinal) (hp : MarkedPath p) (a : α → M) :
    ∃ F : Finset (Run p), CutTail co hp (seed a) F ∧
      ∃ k, ∀ i ≥ k, Suitable A p i a F ∧ OrderBound A p i a := by
  obtain ⟨F,t,k,hk⟩ := eventually_suitable co hp a
  have s := hk k le_rfl
  obtain ⟨l,hl,late⟩ := s.eventually_orderBound co hp
  exact ⟨F,t,l,fun i hi => ⟨s.later (hl.trans hi),late i hi⟩⟩

end VCSimpler.FO.Auxiliary.LabelRead
