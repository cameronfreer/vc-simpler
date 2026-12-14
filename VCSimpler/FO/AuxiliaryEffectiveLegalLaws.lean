module

public import VCSimpler.FO.AuxiliaryEffectiveLegal

/-! # Bounded checks on induced diagrams for S5 -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveLegal

open EffectiveDiagram Primrec Encodable

local macro "bounded_check" : tactic => `(tactic|
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply someSlot
    | apply prUnique
    | apply PrimrecPred.and
    | apply PrimrecPred.or
    | apply prNe
    | apply PrimrecPred.not
    | apply implies
    | apply prEq
    | apply pr_ord
    | apply pr_below
    | apply pr_threshold
    | apply pr_node
    | apply pr_vertex
    | apply pr_parent
    | apply pr_sim
    | apply pr_weight
    | apply prRange
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right
    | exact Primrec.const _)

abbrev Sample := ℕ × List ℕ × EffectiveDiagram.Table

def separated (h : ℕ) (d : List ℕ) (T : EffectiveDiagram.Table) : Prop :=
  (∀ x ∈ d, ∀ i ∈ List.range h, ord T x → ¬ (node T i x ∨ vertex T i x)) ∧
  (∀ x ∈ d, ∀ i ∈ List.range h, ∀ j ∈ List.range h, node T i x → ¬ vertex T j x) ∧
  (∀ x ∈ d, ∀ i ∈ List.range h, ∀ j ∈ List.range h, node T i x → node T j x → i = j) ∧
  (∀ x ∈ d, ∀ i ∈ List.range h, ∀ j ∈ List.range h, vertex T i x → vertex T j x → i = j)

def ordered (h : ℕ) (d : List ℕ) (T : EffectiveDiagram.Table) : Prop :=
  (∀ x ∈ d, ∀ y ∈ d, below T x y → ord T x ∧ ord T y) ∧
  (∀ x ∈ d, ¬ below T x x) ∧
  (∀ x ∈ d, ∀ y ∈ d, ∀ z ∈ d, below T x y → below T y z → below T x z) ∧
  (∀ x ∈ d, ∀ y ∈ d, ord T x → ord T y → x = y ∨ below T x y ∨ below T y x) ∧
  (∀ i ∈ List.range (h+1), ∀ x ∈ d, threshold T i x → ord T x) ∧
  (∀ i ∈ List.range (h+1), uniqueSlot d (threshold T i)) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d,
    threshold T i x → threshold T (i+1) y → below T x y)

set_option maxHeartbeats 1200000 in
theorem primrec_separated : PrimrecPred fun p : Sample => separated p.1 p.2.1 p.2.2 := by
  unfold separated
  bounded_check

set_option maxHeartbeats 1200000 in
theorem primrec_ordered : PrimrecPred fun p : Sample => ordered p.1 p.2.1 p.2.2 := by
  unfold ordered
  bounded_check

variable {M : Type} {m h : ℕ} {e : M ↪ Fin m} {T : EffectiveDiagram.Table} {l : List ℕ}

theorem separated_iff (sp : Spans e l) (ht : T ∈ tables h m) :
    separated h l T ↔
      letI := (read (number e) h T).model
      ∀ s t, s ≠ t → ∀ x : M, InSort s x → ¬ InSort t x := by
  let D := read (number e) h T
  let _ := D.model
  simp only [separated, all_span sp, List.mem_range, read_ord ht, read_node ht, read_vertex ht]
  constructor
  · rintro ⟨a,b,c,d⟩ s t ne x hs ht'
    have N := @Diagram.node_bound M D h rfl
    have V := @Diagram.vertex_bound M D h rfl
    cases s <;> cases t
    · exact ne rfl
    · exact a x _ (N ht') hs (.inl ht')
    · exact a x _ (V ht') hs (.inr ht')
    · exact a x _ (N hs) ht' (.inl hs)
    · exact ne (congrArg SortTag.nodes (c x _ (N hs) _ (N ht') hs ht'))
    · exact b x _ (N hs) _ (V ht') hs ht'
    · exact a x _ (V hs) ht' (.inr hs)
    · exact b x _ (N ht') _ (V hs) ht' hs
    · exact ne (congrArg SortTag.vertices (d x _ (V hs) _ (V ht') hs ht'))
  · intro dis
    refine ⟨?_,?_,?_,?_⟩
    · rintro x i _ o (hn|hv)
      · exact dis .order (.nodes i) (by simp) x o hn
      · exact dis .order (.vertices i) (by simp) x o hv
    · exact fun x i _ j _ => dis (.nodes i) (.vertices j) (by simp) x
    · exact fun x i _ j _ a b => by
        by_contra ne
        exact dis (.nodes i) (.nodes j) (by simp [ne]) x a b
    · exact fun x i _ j _ a b => by
        by_contra ne
        exact dis (.vertices i) (.vertices j) (by simp [ne]) x a b

theorem order_iff (sp : Spans e l) (ht : T ∈ tables h m) :
    separated h l T ∧ ordered h l T ↔
      @FiniteOrderLaws h M (read (number e) h T).model := by
  let _ := (read (number e) h T).model
  rw [separated_iff sp ht]
  simp only [ordered, all_span sp, unique_span sp, List.mem_range, Nat.lt_succ_iff,
    read_ord ht, read_below ht, read_threshold ht, (number e).injective.eq_iff]
  constructor
  · rintro ⟨a,b,c,d,f,g,i,j⟩
    exact ⟨a,b,c,d,f,fun n x hx => g n (Diagram.threshold_bound
      (D := read (number e) h T) rfl hx) x hx,i,j⟩
  · intro a
    exact ⟨a.disjoint,a.typed,a.irrefl,a.trans,a.linear,fun i _ => a.threshold_mem i,
      a.singleton,a.increasing⟩

def tree (h : ℕ) (d : List ℕ) (T : EffectiveDiagram.Table) : Prop :=
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ p ∈ d, parent T i x p → node T (i+1) x ∧ node T i p) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, node T (i+1) x → uniqueSlot d (parent T i x)) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d, ∀ u ∈ d,
    sim T i x y u → node T i x ∧ node T i y ∧ x ≠ y ∧ ord T u) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d,
    node T i x → node T i y → x ≠ y → uniqueSlot d (sim T i x y)) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d, ∀ u ∈ d, sim T i x y u → sim T i y x u) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d, ∀ u ∈ d, ∀ t ∈ d,
    sim T i x y u → threshold T 0 t → ¬ below T u t) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d, ∀ z ∈ d, ∀ u ∈ d, ∀ v ∈ d, ∀ w ∈ d,
    sim T i x y u → sim T i y z v → sim T i x z w → ¬ (below T w u ∧ below T w v)) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d, ∀ p ∈ d, ∀ q ∈ d, ∀ u ∈ d, ∀ v ∈ d,
    parent T i x p → parent T i y q → sim T (i+1) x y u → sim T i p q v → ¬ below T v u)

def weights (h : ℕ) (d : List ℕ) (T : EffectiveDiagram.Table) : Prop :=
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d,
    vertex T i x → vertex T i y → x ≠ y → ∃ u ∈ d, weight T i x y u) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d, ∀ u ∈ d,
    weight T i x y u → vertex T i x ∧ vertex T i y ∧ x ≠ y ∧ ord T u) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d, ∀ u ∈ d, weight T i x y u → weight T i y x u) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d, ∀ u ∈ d, ∀ v ∈ d,
    weight T i x y u → weight T i x y v → u = v) ∧
  (∀ i ∈ List.range h, ∀ x ∈ d, ∀ y ∈ d, ∀ u ∈ d,
    weight T i x y u → threshold T 0 u ∨ ∃ t ∈ d, threshold T (i+1) t ∧ below T t u)

set_option maxHeartbeats 1200000 in
theorem primrec_tree : PrimrecPred fun p : Sample => tree p.1 p.2.1 p.2.2 := by
  unfold tree
  bounded_check

set_option maxHeartbeats 1200000 in
theorem primrec_weights : PrimrecPred fun p : Sample => weights p.1 p.2.1 p.2.2 := by
  unfold weights
  bounded_check

theorem tree_iff (sp : Spans e l) (ht : T ∈ tables h m) :
    tree h l T ↔ @NodeLaws M (read (number e) h T).model := by
  let D := read (number e) h T
  let _ := D.model
  have par {i : ℕ} {x y : M} (p : Parent i x y) : i < h := by
    have a : i+2 ≤ h := ((mem_unmarkedSymbols h _).mp
      (Diagram.symbol_mem (D := D) rfl p)).1
    omega
  have simBound {i : ℕ} {x y u : M} (p : Similarity i x y u) : i < h := by
    have a := ((mem_unmarkedSymbols h _).mp (Diagram.symbol_mem (D := D) rfl p)).1
    cases i <;> exact a
  have nd := @Diagram.node_bound M D h rfl
  simp only [tree, all_span sp, unique_span sp, List.mem_range, read_parent ht, read_node ht,
    read_sim ht, read_ord ht, read_below ht, read_threshold ht, ne_eq, (number e).injective.eq_iff]
  constructor
  · rintro ⟨a,b,c,d,f,g,i,j⟩
    exact ⟨fun n x p r => a n (par r) x p r,
      fun n x r => b n (Nat.lt_of_succ_lt (nd r)) x r,
      fun n x y u r => c n (simBound r) x y u r,
      fun n x y r => d n (nd r) x y r,
      fun n x y u r => f n (simBound r) x y u r,
      fun n x y u t r => g n (simBound r) x y u t r,
      fun n x y z u v w r => i n (simBound r) x y z u v w r,
      fun n x y p q u v r => j n (par r) x y p q u v r⟩
  · intro a
    exact ⟨fun n _ => a.parent_typed n, fun n _ => a.parent n,
      fun n _ => a.similarity_typed n, fun n _ => a.similarity n,
      fun n _ => a.symm n, fun n _ => a.floor n, fun n _ => a.ultrametric n,
      fun n _ => a.monotone n⟩

theorem weights_iff (sp : Spans e l) (ht : T ∈ tables h m) :
    weights h l T ↔ @WeightLaws M (read (number e) h T).model := by
  let D := read (number e) h T
  let _ := D.model
  have wt {i : ℕ} {x y u : M} (p : Weight i x y u) : i < h := by
    have a := ((mem_unmarkedSymbols h _).mp (Diagram.symbol_mem (D := D) rfl p)).1
    cases i <;> exact a
  have vt := @Diagram.vertex_bound M D h rfl
  simp only [weights, all_span sp, some_span sp, List.mem_range, read_vertex ht, read_weight ht,
    read_ord ht, read_below ht, read_threshold ht, ne_eq, (number e).injective.eq_iff]
  constructor
  · rintro ⟨a,b,c,d,f⟩
    exact ⟨fun n x y r => a n (vt r) x y r,
      fun n x y u r => b n (wt r) x y u r,
      fun n x y u r => c n (wt r) x y u r,
      fun n x y u v r => d n (wt r) x y u v r,
      fun n x y u r => f n (wt r) x y u r⟩
  · intro a
    exact ⟨fun n _ => a.total n, fun n _ => a.typed n, fun n _ => a.symm n,
      fun n _ => a.unique n, fun n _ => a.gap n⟩

end VCSimpler.FO.Auxiliary.EffectiveLegal
