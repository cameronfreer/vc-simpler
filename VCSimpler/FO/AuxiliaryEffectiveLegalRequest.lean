module

public import VCSimpler.FO.AuxiliaryEffectiveLegalLaws

/-! # Reconstructing the two carriers and the closed inclusion in S5 -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveLegal

open EffectiveDiagram Primrec Encodable

open ExtensionRequest

variable {I U X : Type} {h n : ℕ} {o r : List ℕ} {T : EffectiveDiagram.Table}
  {e : U ⊕ X ≃ Fin n} {extra : BlockCondition}

/-- All universal non-order positions are old. The last position is
required to be a node or a vertex, as are all other non-order positions. -/
def shape (p : Input) : Prop :=
  let (h,n,o,r,T) := p
  0 < h ∧ (∀ x ∈ List.range n, x ∈ o ∨ x ∈ r) ∧
  (∀ x ∈ o, ord T x) ∧
  (∀ x ∈ List.range (n+1), x ∈ o ∨ ∃ i ∈ List.range h, node T i x ∨ vertex T i x)

theorem prMem {α : Type} [Primcodable α] {l : α → List ℕ} {i : α → ℕ}
    (hi : Primrec i) (hl : Primrec l) : PrimrecPred fun a => i a ∈ l a :=
  ((Primrec.eq (α := ℕ)).exists_mem_list.comp hl hi).of_eq fun _ => by simp

theorem primrec_shape : PrimrecPred shape := by
  change PrimrecPred (fun p : Input => shape p)
  simp only [shape]
  refine (Primrec.nat_lt.comp (const 0) fst).and ?_
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply someSlot
    | apply PrimrecPred.and
    | apply PrimrecPred.or
    | apply prMem
    | apply pr_ord
    | apply pr_node
    | apply pr_vertex
    | apply prRange
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right

def inclusion (old : I ↪ U) : I ⊕ X ↪ (U ⊕ X) ⊕ Unit where
  toFun z := .inl (Sum.map old id z)
  inj' := by
    intro x y
    cases x <;> cases y <;> simp [old.injective.eq_iff]

theorem layout (ho : ∀ i ∈ o, i < n) (hr : ∀ i ∈ r, i < n)
    (cover : ∀ x ∈ List.range n, x ∈ o ∨ x ∈ r) :
    ∃ (I U X : Type) (_ : Finite I) (_ : Finite U) (_ : Finite X)
      (old : I ↪ U) (e : U ⊕ X ≃ Fin n),
      Spans (orders (positions e)) o ∧ Spans ((inclusion old).trans (positions e)) r := by
  let P (i : Fin n) := i.val ∈ o
  let U := {i : Fin n // P i}
  let X := {i : Fin n // ¬ P i}
  let I := {i : U // i.val.val ∈ r}
  let old : I ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
  classical
  let e : U ⊕ X ≃ Fin n := Equiv.sumCompl P
  refine ⟨I,U,X,inferInstance,inferInstance,inferInstance,old,e,?_,?_⟩
  · intro i
    constructor
    · exact fun hi => ⟨⟨⟨i,ho i hi⟩,hi⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact x.property
  · intro i
    constructor
    · intro hi
      by_cases a : i ∈ o
      · exact ⟨.inl ⟨⟨⟨i,hr i hi⟩,a⟩,hi⟩,rfl⟩
      · exact ⟨.inr ⟨⟨i,hr i hi⟩,a⟩,rfl⟩
    · rintro ⟨x|x,rfl⟩
      · exact x.property
      · exact (cover _ (List.mem_range.mpr x.val.isLt)).resolve_left x.property

theorem shape_of_legal [Finite I] [Finite U] [Finite X] {q : ExtensionRequest I U X}
    (a : Represents q e o r T) (hq : q.Legal extra) : shape (q.height,n,o,r,T) := by
  let f := positions e
  have eq := a.full
  change read (number f) q.height T = q.full at eq
  let _ := q.full.model
  refine ⟨hq.positive,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx⟩ := e.surjective ⟨i,List.mem_range.mp hi⟩
    cases x with
    | inl u => exact Or.inl ((a.order _).mpr ⟨u,congrArg Fin.val hx⟩)
    | inr x => exact Or.inr ((a.root _).mpr ⟨.inr x,congrArg Fin.val hx⟩)
  · rw [all_span a.order]
    intro u
    change ord T (number f (orderPos u))
    rw [read_ord a.valid,eq]
    exact hq.ordered.2.1 u
  · rw [all_span (positions_span e)]
    intro x
    have hx := (hq.sort_iff (q.sortAt x) x).mpr rfl
    cases hs : q.sortAt x with
    | order =>
      left
      apply (a.order _).mpr
      rcases x with (u|z)|z
      · exact ⟨u,rfl⟩
      · exact (q.nonorder (.inl z) hs).elim
      · exact (q.nonorder (.inr z) hs).elim
    | nodes i =>
      rw [hs] at hx
      refine Or.inr ⟨i,List.mem_range.mpr (Diagram.node_bound hq.symbols hx),Or.inl ?_⟩
      rw [read_node a.valid,a.full]
      exact hx
    | vertices i =>
      rw [hs] at hx
      refine Or.inr ⟨i,List.mem_range.mpr (Diagram.vertex_bound hq.symbols hx),Or.inr ?_⟩
      rw [read_vertex a.valid,a.full]
      exact hx

/-- The root constants can be recovered from singleton existence there.
Their being old order slots follows from disjointness of the full sorts. -/
theorem reconstruct [Finite I] [Finite U] [Finite X] (old : I ↪ U)
    (so : Spans (orders (positions e)) o)
    (sr : Spans ((inclusion old).trans (positions e)) r)
    (s : shape (h,n,o,r,T)) (ht : T ∈ tables h (n+1))
    (full : @FiniteLaws h _ (read (number (positions e)) h T).model extra)
    (root : @FiniteLaws h _ (read (number ((inclusion old).trans (positions e))) h T).model extra) :
    ∃ q : ExtensionRequest I U X, q.Legal extra ∧ Describes q (h,n,o,r,T) := by
  let f := positions e
  let g := (inclusion old).trans f
  let D := read (number f) h T
  let R := read (number g) h T
  let _ := D.model
  let _ := R.model
  obtain ⟨pos,_,ordSlots,allSlots'⟩ := s
  have sorted : ∀ x : X ⊕ Unit, ∃ t, t ≠ SortTag.order ∧ InSort t (otherPos (U := U) x) := by
    intro x
    let z := otherPos (U := U) x
    rcases (all_span (positions_span e) _).mp allSlots' z with a | ⟨i,_,a|a⟩
    · obtain ⟨u,hu⟩ := (so _).mp a
      have eq : orderPos u = z := (number f).injective hu
      change orderPos u = otherPos x at eq
      cases x <;> simp [orderPos, otherPos] at eq
    · exact ⟨.nodes i,by simp,(read_node (e := f) ht i z).mp a⟩
    · exact ⟨.vertices i,by simp,(read_vertex (e := f) ht i z).mp a⟩
  choose sort nonorder sorts using sorted
  have names : ∀ k : Fin (h+1), ∃ i : I,
      Threshold k.val (orderPos (X := X) (old i)) := by
    intro k
    obtain ⟨z,hz,_⟩ := root.order.singleton k.val (Nat.le_of_lt_succ k.isLt)
    have up : Threshold k.val (inclusion (X := X) old z) :=
      (read_threshold (e := f) ht _ _).mp ((read_threshold (e := g) ht _ _).mpr hz)
    cases z with
    | inl i => exact ⟨i,up⟩
    | inr x =>
      exact (full.order.disjoint _ _ (nonorder (.inl x)) _ (sorts (.inl x))
        (full.order.threshold_mem _ _ up)).elim
  choose named named_ok using names
  let q : ExtensionRequest I U X :=
    { old, height := h, named, lt := fun u v => Below (orderPos (X := X) u) (orderPos v),
      sort, nonorder, full := D }
  refine ⟨q,⟨pos,rfl,?_,sorts,full,root⟩,e,rfl,so,sr,ht,rfl⟩
  refine ⟨fun _ _ eq => Sum.inl.inj (Sum.inl.inj eq),?_,fun _ _ => Iff.rfl,?_⟩
  · exact fun i => (read_ord (e := f) ht (orderPos i)).mp
      (ordSlots _ ((so _).mpr ⟨i,rfl⟩))
  · intro k i
    constructor
    · intro hi
      have eq := (full.order.singleton _ (Nat.le_of_lt_succ k.isLt)).unique hi (named_ok k)
      exact Sum.inl.inj (Sum.inl.inj eq)
    · rintro rfl
      exact named_ok k

end VCSimpler.FO.Auxiliary.EffectiveLegal
