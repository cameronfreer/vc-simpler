module

public import VCSimpler.FO.AuxiliaryUnmarked
public import VCSimpler.FO.AuxiliaryRemarking

/-! # Marking an unmarked model along finite paths -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Remarking

namespace Paint

variable {A : Type} [lang.Structure A] (C : ℕ → A → Prop)

open scoped Classical in
/-- Replace just the unary mark predicates. -/
@[instance_reducible] noncomputable def model : lang.Structure A where
  RelMap {k} r v := match k, r, v with
    | 1, r, v => if r = markSymbol (r.val.1 - 1) then C (r.val.1 - 1) (v 0) else RelMap r v
    | _, r, v => RelMap r v

theorem unary (r : lang.Relations 1) (ne : ∀ n, r ≠ markSymbol n) (v : Fin 1 → A) :
    (model C).RelMap r v ↔ RelMap r v := by
  classical
  change (if r = markSymbol (r.val.1 - 1) then C (r.val.1 - 1) (v 0) else RelMap r v) ↔ _
  simp [ne]

theorem marked (i : ℕ) (x : A) : @Marked A (model C) i x ↔ C i x := by
  have k : (markSymbol i).val.1 - 1 = i := by cases i <;> rfl
  classical
  change (if markSymbol i = markSymbol ((markSymbol i).val.1 - 1) then
    C ((markSymbol i).val.1 - 1) x else RelMap (markSymbol i) ![x]) ↔ _
  simp [k]

theorem sort (s : SortTag) (x : A) : @InSort A (model C) s x ↔ InSort s x := by
  apply unary
  intro n
  cases s with
  | order => cases n <;> intro e <;> cases e
  | nodes i | vertices i => cases i <;> cases n <;> intro e <;> cases e

theorem threshold (i : ℕ) (x : A) : @Threshold A (model C) i x ↔ Threshold i x := by
  apply unary
  intro n e
  have t := (thresholdSymbol_mem_iff i i).mpr le_rfl
  rw [e] at t
  exact markSymbol_notMem i n t

theorem rel {k : ℕ} (r : lang.Relations k) (v : Fin k → A) (ne : k ≠ 1) :
    (model C).RelMap r v ↔ RelMap r v := by
  match k with
  | 0 | _+2 => rfl
  | 1 => exact (ne rfl).elim

theorem transfer_eq (n : ℕ) [NeZero n] (z : A) (a : Fin (width n) → A)
    (b : Fin (width (n+1)) → A) :
    @transfer A (model C) n _ z a b ↔ transfer n z a b := by
  apply rel
  have : 0 < width n := Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos _)
  omega

theorem match_iff {X : Type} (D : Diagram X) {h} (hs : D.symbols = unmarkedSymbols h)
    (v : X → A) : @Diagram.Matches X A (model C) D v ↔ D.Matches v := by
  unfold Diagram.Matches
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun a =>
    iff_congr ?_ Iff.rfl
  obtain ⟨⟨k,r⟩,hr⟩ := s
  change (model C).RelMap r _ ↔ RelMap r _
  by_cases ek : k = 1
  · subst k
    apply unary
    rintro n rfl
    rw [hs] at hr
    exact markSymbol_notMem h n hr
  · exact rel C r _ ek

theorem order (l : ReductLaws A) : @OrderLaws A (model C) := by
  apply @OrderLaws.mk A (model C) <;> try simp only [InOrder, sort, threshold]
  · exact l.order.disjoint
  · exact l.order.typed
  · exact l.order.irrefl
  · exact l.order.trans
  · exact l.order.linear
  · exact l.order.dense
  · exact l.order.noMin
  · exact l.order.noMax
  · exact l.order.threshold_mem
  · exact l.order.singleton
  · exact l.order.increasing

theorem nodes (l : ReductLaws A) : @NodeLaws A (model C) := by
  apply @NodeLaws.mk A (model C) <;> try simp only [InOrder, Node, sort, threshold]
  · exact l.nodes.parent_typed
  · exact l.nodes.parent
  · exact l.nodes.similarity_typed
  · exact l.nodes.similarity
  · exact l.nodes.symm
  · exact l.nodes.floor
  · exact l.nodes.ultrametric
  · exact l.nodes.monotone

theorem weights (l : ReductLaws A) : @WeightLaws A (model C) := by
  apply @WeightLaws.mk A (model C) <;> try simp only [InOrder, Vertex, sort, threshold]
  · exact l.weights.total
  · exact l.weights.typed
  · exact l.weights.symm
  · exact l.weights.unique
  · exact l.weights.gap

theorem typing (l : ReductLaws A) : @RowTyping A (model C) := by
  intro n nz a u v t
  have p := l.typing n a u v t
  apply @RowTyped.mk A (model C) n _ a u v <;> simp only [Vertex, sort, threshold]
  · exact p.vertex
  · exact p.light
  · exact p.grade
  · exact p.entry

theorem tables (l : ReductLaws A) : @TableLaws admitted A (model C) := by
  simp only [TableLaws, Light, Vertex, sort, threshold]
  exact l.tables

theorem maps (l : ReductLaws A) (n : ℕ) [NeZero n] : @MapLaws n _ A (model C) := by
  apply @MapLaws.mk n _ A (model C) <;> simp only [MapClause.Typed, MapClause.Active, MapClause.Listed,
    Vertex, Node, sort, threshold, transfer_eq]
  · exact (l.maps n).typed
  · exact (l.maps n).perm
  · exact (l.maps n).unique
  · exact (l.maps n).total

theorem mapWeights (l : ReductLaws A) (n : ℕ) [NeZero n] : @MapWeightLaws n _ A (model C) := by
  simp only [MapWeightLaws, DefinedTransfer, SetWeight, weightValues, threshold, transfer_eq]
  exact l.mapWeights n

theorem blocks (l : ReductLaws A) (n : ℕ) [NeZero n] : @MapBlockLaws n _ A (model C) := by
  simp only [MapBlockLaws, BlockTransport, DefinedTransfer, threshold, transfer_eq]
  exact l.blocks n

theorem extension (l : ReductLaws A) (I U X : Type) [Finite I] [Finite U] [Finite X]
    (q : ExtensionRequest I U X) (hq : q.Legal MapBlockLaws) :
    @ExtensionRequest.Holds I U X q A (model C) := by
  simp only [ExtensionRequest.Holds, ExtensionRequest.Ordered, InOrder, sort, threshold,
    match_iff C q.root hq.root_symbols, match_iff C q.full hq.symbols]
  exact l.extend I U X q hq

end Paint

namespace ReductLaws

variable {A : Type} [lang.Structure A] (l : ReductLaws A)

include l in
/-- Every nonempty level supplies a path through all lower levels. -/
theorem ancestors (n : ℕ) (x : A) (hx : Node n x) :
    ∃ p : ℕ → A, p n = x ∧ (∀ i ≤ n, Node i (p i)) ∧
      ∀ i < n, Parent i (p (i+1)) (p i) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => x, rfl, ?_, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    rintro i hi
    exact (Nat.eq_zero_of_le_zero hi).symm ▸ hx
  | succ n ih =>
    obtain ⟨y, hy⟩ := (l.nodes.parent n x hx).exists
    obtain ⟨p, e, nodes, par⟩ := ih y (l.nodes.parent_typed _ _ _ hy).2
    refine ⟨fun i => if i ≤ n then p i else x, by simp, ?_, ?_⟩
    · intro i hi
      by_cases b : i ≤ n
      · simpa [b] using nodes i b
      · obtain rfl : i = n+1 := by omega
        simpa using hx
    · intro i hi
      by_cases b : i < n
      · simpa [b, b.le] using par i b
      · obtain rfl : i = n := by omega
        simpa [e] using hy

noncomputable def path (n : ℕ) : ℕ → A :=
  (l.ancestors n (l.populated n).choose (l.populated n).choose_spec).choose

theorem path_spec (n : ℕ) : (∀ i ≤ n, Node i (l.path n i)) ∧
    ∀ i < n, Parent i (l.path n (i+1)) (l.path n i) :=
  (l.ancestors n (l.populated n).choose (l.populated n).choose_spec).choose_spec.2

def ball (n i : ℕ) (x : A) := Node i x ∧ Close l.order i (l.path n i) x

theorem ball_iff (n i : ℕ) (x y : A) (hx : l.ball n i x) (hy : Node i y) :
    l.ball n i y ↔ x = y ∨ ∃ t z, Threshold (i+1) t ∧ Similarity i x y z ∧
      (t = z ∨ Below t z) := by
  constructor
  · intro h
    rcases (hx.2.symm l.nodes).trans h.2 l.nodes with e | ⟨z,s,b⟩
    · exact .inl e
    exact .inr ⟨_, z, l.order.threshold_value _, s, b⟩
  · intro h
    refine ⟨hy, hx.2.trans ?_ l.nodes⟩
    rcases h with e | ⟨t,z,ht,s,b⟩
    · exact .inl e
    rw [(l.order.threshold_iff _ _).mp ht] at b
    exact .inr ⟨z,s,b⟩

theorem marks (c : MarkClause) :
    ∃ k, ∀ n ≥ k, @Sentence.Realize lang A (Paint.model (l.ball n)) c.sentence := by
  simp only [MarkClause.realize_iff]
  cases c with
  | typed i =>
    refine ⟨0, fun n _ => ?_⟩
    simp only [MarkClause.Holds, Paint.marked, Node, Paint.sort]
    exact fun _ h => h.1
  | nonempty i =>
    refine ⟨i, fun n le => ?_⟩
    simp only [MarkClause.Holds, Paint.marked]
    exact ⟨_, (l.path_spec n).1 i le, .inl rfl⟩
  | inside i =>
    refine ⟨0, fun n _ => ?_⟩
    simp only [MarkClause.Holds, Paint.marked, Paint.threshold]
    exact fun x y a b => (l.ball_iff n i x y a b.1).mp b
  | closed i =>
    refine ⟨0, fun n _ => ?_⟩
    simp only [MarkClause.Holds, Paint.marked, Node, Paint.sort, Paint.threshold]
    exact fun x y t z a b c => (l.ball_iff n i x y a b).mpr (.inr ⟨t,z,c⟩)
  | parent i =>
    refine ⟨i+1, fun n le => ?_⟩
    simp only [MarkClause.Holds, Paint.marked]
    intro x y hx hy
    refine ⟨?_, ?_⟩
    · exact (l.nodes.parent_typed i x y hy).2
    · rcases hx.2.parent_strict l.nodes ((l.path_spec n).2 i le) hy with e | ⟨t, s, b⟩
      · exact .inl e
      exact .inr ⟨t,s,.inr b⟩

theorem eventual (σ : lang.Sentence) (hs : σ ∈ theory) :
    ∃ k, ∀ n ≥ k, @Sentence.Realize lang A (Paint.model (l.ball n)) σ := by
  have localSat (n : ℕ) :
      @Theory.Model lang A (Paint.model (l.ball n))
        (orderTheory ∪ nodeTheory ∪ weightTheory ∪ rowTypingTheory ∪ tableTheory admitted ∪
          mapTheory ∪ mapWeightTheory ∪ mapBlockTheory ∪ legalExtensionTheory MapBlockLaws) := by
    simp only [Theory.model_union_iff, model_order_iff, model_node_iff, model_weight_iff,
      model_rowTyping_iff, model_table_iff, model_map_iff, model_mapWeight_iff, model_mapBlock_iff,
      model_legalExtension_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨Paint.order _ l, Paint.nodes _ l⟩, Paint.weights _ l⟩, Paint.typing _ l⟩,
      Paint.tables _ l⟩, Paint.maps _ l⟩, Paint.mapWeights _ l⟩, Paint.blocks _ l⟩,
      Paint.extension _ l⟩
  by_cases h : σ ∈ markTheory
  · obtain ⟨c, rfl⟩ := h
    exact l.marks c
  · refine ⟨0, fun n _ => (localSat n).realize_of_mem σ ?_⟩
    simp only [theory, localTheory, Set.mem_union] at hs ⊢
    tauto

include l in
/-- Choose longer paths for larger finite fragments, then apply first-order
compactness. An infinite branch in the unmarked model is unnecessary. -/
theorem satisfiable [Nonempty A] : theory.IsSatisfiable := by
  classical
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro T sub
  choose k hk using fun σ : T => l.eventual _ (sub σ.property)
  let n := Finset.univ.sup k
  let m := Paint.model (l.ball n)
  have sat : A ⊨ (T : lang.Theory) := by
    rw [Theory.model_iff]
    intro σ hσ
    exact hk ⟨σ,hσ⟩ n (Finset.le_sup (f := k) (Finset.mem_univ _))
  exact ⟨Theory.ModelType.of _ A⟩

end ReductLaws

theorem satisfiable_of_steps (seed : ∀ h, 0 < h → Stage h) (gaps : OrderSteps)
    (am : Amalgamation) : theory.IsSatisfiable := by
  obtain ⟨M⟩ := reduct_satisfiable seed gaps am
  exact (reduct_laws M.is_model).satisfiable

end VCSimpler.FO.Auxiliary.Construction
