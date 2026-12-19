module

public import VCSimpler.FO.WideOrderCut

/-! # Atomic agreement for a retained partial match

The stock calculation in AuxiliaryExceptional is private. Its proof is
repeated here to expose the order-independent fact about high symbols.
Only threshold equality has to be checked above the finite stock.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideOrder

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction UnsignedCode

variable {M N : Type} [lang.Structure M] [lang.Structure N] {h i : ℕ} {x : M}

private theorem node_lt (A : Laws M) (k : Retained h x) (n : Node i x) : i < h := by
  rcases k with o | ⟨j,hj,v⟩ | ⟨j,_,v⟩
  · exact (A.order.disjoint (.nodes i) .order (by simp) x n o).elim
  · by_contra bad
    exact A.order.disjoint (.nodes i) (.nodes j) (by simp; omega) x n v
  · exact (A.order.disjoint (.nodes i) (.vertices j) (by simp) x n v).elim

private theorem vertex_lt (A : Laws M) (k : Retained h x) (n : Vertex i x) : i < h := by
  rcases k with o | ⟨j,_,v⟩ | ⟨j,hj,v⟩
  · exact (A.order.disjoint (.vertices i) .order (by simp) x n o).elim
  · exact (A.order.disjoint (.vertices i) (.nodes j) (by simp) x n v).elim
  · by_contra bad
    exact A.order.disjoint (.vertices i) (.vertices j) (by simp; omega) x n v

/-- A true unmarked atom on retained arguments outside the stock is a threshold. -/
theorem high_unmarked (A : Laws M) (s : Σ k, lang.Relations k)
    (um : Unmarked s.2.val.1 s.2.val.2)
    (high : h < s.2.val.1) (t : Fin s.1 → M) (keep : ∀ j, Retained h (t j))
    (rel : RelMap s.2 t) : ∃ i, s = ⟨1,thresholdSymbol i⟩ := by
  have nodes (i : ℕ) (hi : h < i+1) (a : Fin 1 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (SortTag.nodes i).symbol a) : False := by
    rw [show a = ![a 0] by funext j; fin_cases j; rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi)) (node_lt A (k 0) (i := i) v)
  have vertices (i : ℕ) (hi : h < i+1) (a : Fin 1 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (SortTag.vertices i).symbol a) : False := by
    rw [show a = ![a 0] by funext j; fin_cases j; rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi)) (vertex_lt A (k 0) (i := i) v)
  have sim (i : ℕ) (hi : h < i+1) (a : Fin 3 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (similaritySymbol i) a) : False := by
    rw [show a = ![a 0,a 1,a 2] by funext j; fin_cases j <;> rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi))
      (node_lt A (k 0) (A.nodes.similarity_typed i (a 0) (a 1) (a 2) v).1)
  have wt (i : ℕ) (hi : h < i+1) (a : Fin 3 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (weightSymbol i) a) : False := by
    rw [show a = ![a 0,a 1,a 2] by funext j; fin_cases j <;> rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi))
      (vertex_lt A (k 0) (A.weights.typed i (a 0) (a 1) (a 2) v).1)
  have tab (n : ℕ) [NeZero n] (hi : h < n) (a : Fin (RowTyping.arity n) → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (ForRule.tableSymbol .factorial n) a) :
      False := by
    let j : Fin (width n) := ⟨0, Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos _)⟩
    have lt := vertex_lt A (k _) ((A.typing.raw (n := n) a v).vertex 0 j)
    omega
  have par (i : ℕ) (hi : h < i+2) (a : Fin 2 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (parentSymbol i) a) : False := by
    rw [show a = ![a 0,a 1] by funext j; fin_cases j <;> rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi))
      (node_lt A (k 0) (A.nodes.parent_typed i (a 0) (a 1) v).1)
  have tr (n : ℕ) [NeZero n] (hi : h < n+1) (a : Fin (1 + width n + width (n+1)) → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (transferSymbol n) a) : False := by
    obtain ⟨z,l,y,rfl⟩ := exists_transferPack n a
    obtain ⟨_,nz,_⟩ := (A.maps n).typed z l y v
    have kz : Retained h z := by
      simpa only [transferPack, Fin.append_left] using
        k (Fin.castAdd (width (n+1)) (Fin.castAdd (width n) (0 : Fin 1)))
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi)) (node_lt A kz nz)
  rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
  change h < i at high
  change Unmarked i r at um
  match i,r with
  | 0,_ => exact (Nat.not_lt_zero _ high).elim
  | 1,.constant => exact ⟨1,rfl⟩
  | 1,.nodes => exact (nodes 0 high t keep rel).elim
  | 1,.vertices => exact (vertices 0 high t keep rel).elim
  | 1,.marked => exact (um rfl).elim
  | 1,.similarity => exact (sim 0 high t keep rel).elim
  | 1,.weight => exact (wt 0 high t keep rel).elim
  | 1,.table => exact (tab 1 high t keep rel).elim
  | i+2,.inl .constant => exact ⟨i+2,rfl⟩
  | i+2,.inl .nodes => exact (nodes (i+1) high t keep rel).elim
  | i+2,.inl .vertices => exact (vertices (i+1) high t keep rel).elim
  | _+2,.inl .marked => exact (um rfl).elim
  | i+2,.inl .similarity => exact (sim (i+1) high t keep rel).elim
  | i+2,.inl .weight => exact (wt (i+1) high t keep rel).elim
  | i+2,.inl .table => exact (tab (i+2) high t keep rel).elim
  | i+2,.inr .parent => exact (par i high t keep rel).elim
  | i+2,.inr .transport => exact (tr (i+1) high t keep rel).elim

variable {A : Laws M} {B : Laws N} {e : WideOrder A.order B.order} {P : Set M} {f : P → N}

namespace Match

variable (m : Match A B e h P f) (keep : ∀ x ∈ P, Retained (h+1) x)
include m keep

theorem all_heights (l : ℕ) : (diagram l (Subtype.val : P → M)).Matches f := by
  have kf (a : P) : Retained (h+1) (f a) := by
    rw [← retained_iff (h+1) f a,← eq_diagram rfl m.matched]
    exact (retained_iff _ _ _).mpr (keep _ a.property)
  refine ⟨m.matched.1,?_⟩
  rintro ⟨s,hs⟩ a
  change RelMap s.2 (f ∘ a) ↔ RelMap s.2 (Subtype.val ∘ a)
  have um := ((mem_unmarkedSymbols _ _).mp hs).2
  by_cases lo : s.2.val.1 ≤ h+1
  · exact m.matched.2 ⟨s,(mem_unmarkedSymbols _ _).mpr ⟨lo,um⟩⟩ a
  have hi := Nat.lt_of_not_ge lo
  by_cases con : ∃ i, s = ⟨1,thresholdSymbol i⟩
  · obtain ⟨i,rfl⟩ := con
    change RelMap (thresholdSymbol i) (f ∘ a) ↔ RelMap (thresholdSymbol i) (Subtype.val ∘ a)
    rw [show f ∘ a = ![f (a 0)] by funext j; fin_cases j; rfl,
      show Subtype.val ∘ a = ![(a 0).val] by funext j; fin_cases j; rfl]
    change Threshold i (f (a 0)) ↔ Threshold i (a 0).val
    rw [A.order.threshold_iff,B.order.threshold_iff]
    exact (m.order_eq (a 0) (e.point i)).symm
  exact iff_of_false (fun v => con (high_unmarked B s um hi _ (fun j => kf (a j)) v))
    (fun v => con (high_unmarked A s um hi _ (fun j => keep _ (a j).property) v))

theorem marked (i : ℕ) (a : P) : Marked i (f a) ↔ Marked i a.val := by
  have node : Node i (f a) ↔ Node i a.val := by
    have eq := Restriction.node_iff (i+1) f i a
    rw [← eq_diagram rfl (m.all_heights keep (i+1)),Restriction.node_iff] at eq
    simpa only [Nat.lt_succ_self,true_and] using eq.symm
  by_cases n : Node i a.val
  · have hi := Nat.le_of_lt_succ (node_lt A (keep _ a.property) n)
    exact ((m.cuts a i hi n).marked_iff A B).symm
  exact iff_of_false (fun t => n (node.mp (B.marks.typed _ _ t))) (fun t => n (A.marks.typed _ _ t))

/-- The atomic agreement required by `CutLift.Match.ofMap`. -/
theorem atom (s : Σ k, lang.Relations k) (a : Fin s.1 → P) :
    RelMap s.2 (f ∘ a) ↔ RelMap s.2 (Subtype.val ∘ a) := by
  by_cases um : Unmarked s.2.val.1 s.2.val.2
  · exact (m.all_heights keep s.2.val.1).2 ⟨s,(mem_unmarkedSymbols _ _).mpr ⟨le_rfl,um⟩⟩ a
  have mark : ∃ i, s = ⟨1,markSymbol i⟩ := by
    rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
    change ¬ Unmarked i r at um
    match i with
    | 0 => exact (um trivial).elim
    | 1 =>
      obtain rfl : r = UnsignedCode.Level.marked := not_not.mp um
      exact ⟨0,rfl⟩
    | i+2 =>
      obtain rfl : r = Sum.inl UnsignedCode.Level.marked := not_not.mp um
      exact ⟨i+1,rfl⟩
  obtain ⟨i,rfl⟩ := mark
  change RelMap (markSymbol i) (f ∘ a) ↔ RelMap (markSymbol i) (Subtype.val ∘ a)
  rw [show f ∘ a = ![f (a 0)] by funext j; fin_cases j; rfl,
    show Subtype.val ∘ a = ![(a 0).val] by funext j; fin_cases j; rfl]
  exact m.marked keep i _

end Match

end VCSimpler.FO.Auxiliary.WideOrder
