module

public import VCSimpler.FO.AuxiliaryExceptionLimit

/-! # The finite near path and the exceptional isomorphism theorem

In the cofinal case the near nodes, if any, form a single chain.
Matching them by level and the order by a threshold isomorphism
already preserves every relation on this part of the model.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Exceptional

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction UnsignedCode

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {A : Laws M} {B : Laws N} {e : ThresholdIso A.order B.order}
  {i : ℕ} {x z : M} {y : N}

/-- Correspondence on the order and the near path. -/
def Align (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order) (x : M) (y : N) : Prop :=
  (∃ a : OrderPoint M, x = a.val ∧ y = (e.toEquiv a).val) ∨
  ∃ i, Near i x ∧ Near i y

namespace Align

theorem symm (r : Align A B e x y) : Align B A e.symm y x := by
  rcases r with ⟨a,rfl,rfl⟩ | ⟨i,u,v⟩
  · exact .inl ⟨_,rfl,congrArg Subtype.val (e.toEquiv.symm_apply_apply a).symm⟩
  · exact .inr ⟨i,v,u⟩

theorem order (r : Align A B e x y) (hx : InOrder x) : y = (e.toEquiv ⟨x,hx⟩).val := by
  rcases r with ⟨a,rfl,rfl⟩ | ⟨i,u,_⟩
  · rfl
  · exact (A.order.disjoint .order (.nodes i) (by simp) _ hx u.node).elim

theorem node (r : Align A B e x y) (n : Node i x) : Near i x ∧ Near i y := by
  rcases r with ⟨a,rfl,_⟩ | ⟨j,u,v⟩
  · exact (A.order.disjoint .order (.nodes i) (by simp) _ a.property n).elim
  · have eq : i = j := by
      by_contra ne
      exact A.order.disjoint (.nodes i) (.nodes j) (by simpa using ne) _ n u.node
    exact eq.symm ▸ And.intro u v

theorem noVertex (r : Align A B e x y) (i : ℕ) : ¬ Vertex i x := by
  rcases r with ⟨a,rfl,_⟩ | ⟨j,u,_⟩
  · exact A.order.disjoint .order (.vertices i) (by simp) _ a.property
  · exact A.order.disjoint (.nodes j) (.vertices i) (by simp) _ u.node

theorem injective (co : A.order.Cofinal) (r : Align A B e x y) (s : Align A B e z y) : x = z := by
  rcases r with ⟨a,rfl,rfl⟩ | ⟨i,u,v⟩
  · have eq := s.symm.order (e.toEquiv a).property
    exact (congrArg Subtype.val (e.toEquiv.symm_apply_apply a)).symm.trans eq.symm
  · exact u.unique (s.symm.node v.node).2 A.order A.nodes A.marks co

private theorem sends (co : A.order.Cofinal) (s : Σ k, lang.Relations k)
    (a : Fin s.1 → M) (b : Fin s.1 → N) (r : ∀ j, Align A B e (a j) (b j)) :
    RelMap s.2 a → RelMap s.2 b := by
  let send {n : ℕ} (t : lang.Relations n) :=
    ∀ (a : Fin n → M) (b : Fin n → N), (∀ j, Align A B e (a j) (b j)) →
      RelMap t a → RelMap t b
  have one (t : lang.Relations 1)
      (u : ∀ {x y}, Align A B e x y → RelMap t ![x] → RelMap t ![y]) : send t := by
    intro v w h
    rw [show v = ![v 0] by funext j; fin_cases j; rfl,
      show w = ![w 0] by funext j; fin_cases j; rfl]
    exact u (h 0)
  have two (t : lang.Relations 2)
      (u : ∀ {x y z w}, Align A B e x y → Align A B e z w → RelMap t ![x,z] → RelMap t ![y,w]) :
      send t := by
    intro v w h
    rw [show v = ![v 0,v 1] by funext j; fin_cases j <;> rfl,
      show w = ![w 0,w 1] by funext j; fin_cases j <;> rfl]
    exact u (h 0) (h 1)
  have th (i) : send (thresholdSymbol i) := by
    apply one
    intro x y h v
    have o := A.order.threshold_mem i x v
    rw [h.order o]
    exact (e.threshold_iff i ⟨x,o⟩).mpr v
  have nd (i) : send (SortTag.nodes i).symbol :=
    one _ (fun h v => (h.node (i := i) v).2.node)
  have vt (i) : send (SortTag.vertices i).symbol :=
    one _ (fun h v => (h.noVertex i v).elim)
  have mk (i) : send (markSymbol i) :=
    one _ (fun h v => (h.node (A.marks.typed i _ v)).2.marked B.marks)
  have par (i) : send (parentSymbol i) := by
    apply two
    intro x y z w h k v
    obtain ⟨nx,nz⟩ := A.nodes.parent_typed i x z v
    have u := (h.node nx).2
    obtain ⟨p,t⟩ := (B.nodes.parent i _ u.node).exists
    have eq := ((u.parent B.nodes B.marks t).unique (k.node nz).2 B.order B.nodes B.marks
      (e.cofinal_iff.mp co))
    exact eq ▸ t
  have sim (i) : send (similaritySymbol i) := by
    intro v w h t
    rw [show v = ![v 0,v 1,v 2] by funext j; fin_cases j <;> rfl] at t
    obtain ⟨nx,nz,ne,_⟩ := A.nodes.similarity_typed i (v 0) (v 1) (v 2) t
    exact (ne (((h 0).node nx).1.unique ((h 1).node nz).1 A.order A.nodes A.marks co)).elim
  have wt (i) : send (weightSymbol i) := by
    intro v w h t
    rw [show v = ![v 0,v 1,v 2] by funext j; fin_cases j <;> rfl] at t
    exact ((h 0).noVertex i (A.weights.typed i (v 0) (v 1) (v 2) t).1).elim
  have first (n : ℕ) [NeZero n] : Fin (width n) :=
    ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)⟩
  have tab (n : ℕ) [NeZero n] : send (ForRule.tableSymbol .factorial n) := by
    intro v w h t
    exact ((h _).noVertex _ ((A.typing.raw (n := n) v t).vertex 0 (first n))).elim
  have tr (n : ℕ) [NeZero n] : send (transferSymbol n) := by
    intro v w h t
    obtain ⟨z,l,u,rfl⟩ := exists_transferPack n v
    obtain ⟨_,_,_,input,_⟩ := (A.maps n).typed z l u t
    have h' := h (Fin.castAdd (width (n+1)) (Fin.natAdd 1 (first n)))
    simp only [transferPack,Fin.append_left,Fin.append_right] at h'
    exact (h'.noVertex _ (input.2.1 (first n))).elim
  suffices send s.2 from this a b r
  clear r a b
  rcases s with ⟨_,⟨⟨i,u⟩,rfl⟩⟩
  match i,u with
  | 0,.order =>
    apply one
    intro x y h v
    rw [h.order v]
    exact (e.toEquiv ⟨x,v⟩).property
  | 0,.lt =>
    apply two
    intro x y z w h k v
    obtain ⟨ox,oz⟩ := A.order.typed x z v
    rw [h.order ox,k.order oz]
    exact (e.below_iff ⟨x,ox⟩ ⟨z,oz⟩).mpr v
  | 0,.initial => exact th 0
  | 1,.constant => exact th 1
  | 1,.nodes => exact nd 0
  | 1,.vertices => exact vt 0
  | 1,.marked => exact mk 0
  | 1,.similarity => exact sim 0
  | 1,.weight => exact wt 0
  | 1,.table => exact tab 1
  | i+2,.inl .constant => exact th (i+2)
  | i+2,.inl .nodes => exact nd (i+1)
  | i+2,.inl .vertices => exact vt (i+1)
  | i+2,.inl .marked => exact mk (i+1)
  | i+2,.inl .similarity => exact sim (i+1)
  | i+2,.inl .weight => exact wt (i+1)
  | i+2,.inl .table => exact tab (i+2)
  | i+2,.inr .parent => exact par i
  | i+2,.inr .transport => exact tr (i+1)

theorem atom (co : A.order.Cofinal) {k : ℕ} (s : lang.Relations k)
    {a : Fin k → M} {b : Fin k → N} (r : ∀ j, Align A B e (a j) (b j)) :
    RelMap s b ↔ RelMap s a :=
  ⟨sends (e.cofinal_iff.mp co) ⟨k,s⟩ b a (fun j => (r j).symm),
    sends co ⟨k,s⟩ a b r⟩

end Align


/-- In the cofinal exceptional case take all the near nodes together
with the thresholds through the first missing level. -/
theorem Stage.cofinal (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (co : A.order.Cofinal) (miss : ¬ ∀ i, NearLevel M i)
    (levels : ∀ i, NearLevel M i → NearLevel N i) : Nonempty (Stage A B e) := by
  obtain ⟨k,hk⟩ := (nearLevels_cases A.nodes A.marks).resolve_left miss
  let O := Set.range (fun j : Fin (k+2) => A.order.value j.val)
  let D := {x : M | ∃ i, Near i x}
  let P := O ∪ D
  have fin : P.Finite := by
    obtain ⟨p,_,hp⟩ := markedThrough_near A.nodes A.marks k
    apply Set.Finite.union (Set.finite_range _)
    apply (Set.finite_range (fun j : Fin k => p j.val)).subset
    rintro x ⟨i,u⟩
    have hi := (hk i).mp ⟨x,u⟩
    exact ⟨⟨i,hi⟩,(hp i hi.le ⟨x,u⟩).unique u A.order A.nodes A.marks co⟩
  have keep : ∀ x ∈ P, Retained (k+1) x := by
    rintro _ (⟨j,rfl⟩ | ⟨i,v⟩)
    · exact .inl (A.order.value_mem _)
    · exact .inr (.inl ⟨i,Nat.lt_succ_of_lt ((hk i).mp ⟨_,v⟩),v.node⟩)
  have ex (x : P) : ∃ y, Align A B e x.val y := by
    rcases x with ⟨_,⟨j,rfl⟩|⟨i,v⟩⟩
    · exact ⟨_,.inl ⟨A.order.point j.val,rfl,rfl⟩⟩
    · obtain ⟨y,w⟩ := levels i ⟨_,v⟩
      exact ⟨y,.inr ⟨i,v,w⟩⟩
  choose f hf using ex
  have cl : ClosedThrough (k+1) P := by
    constructor
    · intro i _ x hx y par
      have nx := ((hf ⟨x,hx⟩).node (A.nodes.parent_typed i x y par).1).1
      exact .inr ⟨i,nx.parent A.nodes A.marks par⟩
    · intro n nz _ z _ a ha y tr
      obtain ⟨_,_,_,input,_⟩ := (A.maps n).typed _ _ _ tr
      let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos _)⟩
      exact ((hf ⟨_,ha (Set.mem_range_self j)⟩).noVertex _ (input.2.1 j)).elim
    · intro i hi t ht
      exact .inl ⟨⟨i,Nat.lt_succ_of_le hi⟩,((A.order.threshold_iff i t).mp ht).symm⟩
    · intro i _ x hx y hy t s
      obtain ⟨u,v,ne,_⟩ := A.nodes.similarity_typed _ _ _ _ s
      exact (ne (((hf ⟨_,hx⟩).node u).1.unique ((hf ⟨_,hy⟩).node v).1
        A.order A.nodes A.marks co)).elim
    · intro i _ x hx y _ t w
      exact ((hf ⟨_,hx⟩).noVertex _ (A.weights.typed _ _ _ _ w).1).elim
  have m : (diagram (k+1) (Subtype.val : P → M)).Matches f := by
    refine ⟨?_,fun s t => Align.atom co s.val.2
      (a := Subtype.val ∘ t) (b := f ∘ t) (fun j => hf (t j))⟩
    intro x z eq
    exact Subtype.ext ((hf x).injective co (eq.symm ▸ hf z : Align A B e z.val (f x)))
  refine ⟨⟨k,P,f,fin,keep,⟨cl,m,fun x => (hf x).order,
    fun x _ _ n => .inl ((hf x).node n)⟩,?_⟩⟩
  rintro _ i ⟨x,nx⟩
  exact ⟨⟨x,.inr ⟨i,nx⟩⟩,nx⟩

/-- With equal codes and equal unused counts, every pair of countable
models outside the cofinal full-path case is isomorphic. -/
theorem isomorphic [Countable M] [Countable N] (A : Laws M) (B : Laws N)
    (bad : ¬ (A.order.Cofinal ∧ ∀ i, NearLevel M i))
    (code : orderPathCode A.order A.nodes A.marks = orderPathCode B.order B.nodes B.marks)
    (eq : (unused M).encard = (unused N).encard) : Nonempty (M ≃[lang] N) := by
  obtain ⟨⟨e⟩,levels⟩ := (orderPathCode_eq_iff A.order A.nodes A.marks
    B.order B.nodes B.marks).mp code
  have start : Nonempty (Stage A B e) := by
    by_cases co : A.order.Cofinal
    · exact Stage.cofinal A B e co (fun all => bad ⟨co,all⟩) (fun i => (levels i).mp)
    · exact Stage.bounded A B e co
  obtain ⟨p⟩ := start
  obtain ⟨f,_⟩ := p.extend levels eq
  exact ⟨f⟩

end VCSimpler.FO.Auxiliary.Exceptional
