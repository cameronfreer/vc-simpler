module

public import VCSimpler.FO.AuxiliaryMarking
public import VCSimpler.FO.AuxiliaryHighNode

/-! # Starting a path in the unmarked reduct

Before scheduling a system we need a branch in the given carrier.
Apply unmarked S5 to the chain below a single node, with no vertices
and no other node at the new level. This provides a child without
assuming the existence of any marks.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction.ReductLaws

open FirstOrder FirstOrder.Language Restriction Remarking

variable {M X : Type} [lang.Structure M] [lang.Structure X]

/-- When all order points are already in the root, its realization
supplies the order map required by the unmarked extension theorem. -/
private theorem orderMap {h : ℕ} {P : Set X} {f : P → M}
    (all : ∀ x : X, InOrder x → x ∈ P)
    (m : (diagram h (Subtype.val : P → X)).Matches f) :
    ∃ u : {x : X // InOrder x} → M, OrderMatchThrough h u ∧
      ∀ a : P, ∀ ha : InOrder a.val, f a = u ⟨a.val,ha⟩ := by
  let j : {x : X // InOrder x} → P := fun a => ⟨a.val,all _ a.property⟩
  have eq := eq_diagram rfl m
  refine ⟨f ∘ j,⟨m.1.comp (fun _ _ e => Subtype.ext (congrArg (Subtype.val : P → X) e)),?_,?_,?_⟩,
    fun _ _ => rfl⟩
  · intro x
    have a := (inOrder_iff h (Subtype.val : P → X) (j x)).mpr x.property
    rw [eq] at a
    exact (inOrder_iff h f _).mp a
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,← below_iff h f,← eq]
    exact below_iff h (Subtype.val : P → X) _ _
  · intro i hi x
    have t := threshold_iff h f i (j x)
    rw [← eq,Restriction.threshold_iff] at t
    exact (and_iff_right hi).symm.trans (t.symm.trans (and_iff_right hi))

/-- Realize the parent of a new top node using just the extension
part of the reduct laws. -/
private theorem childOfRequest [Finite X] (L : ReductLaws M)
    (r : HighNode.Request X Empty) {n : ℕ} (hn : r.n = n+1)
    (f : X → M) (m : (diagram (r.n+1) (id : X → X)).Matches f) :
    ∃ w, Parent n w (f r.p) := by
  let _ := r.model
  let P := Set.range (some : X → Option X)
  let Q : Set (Option X) := Set.univ
  have full : ClosedThrough (r.n+1) Q := by
    constructor <;> intros <;> first | exact Set.subset_univ _ | exact Set.mem_univ _
  have old : (diagram (r.n+1) (some : X → Option X)).Matches f :=
    ⟨m.1,fun s a => (m.2 s a).trans (r.old s.val.2 a).symm⟩
  obtain ⟨v,mv,hv⟩ := reindex_match (Option.some_injective X) old
    (g := (Subtype.val : P → Option X)) Subtype.val_injective (by rw [Subtype.range_val])
  have all : ∀ x : Option X, InOrder x → x ∈ P := by
    rintro (_|x) hx
    · exact (r.nonorder hx).elim
    · exact Set.mem_range_self x
  obtain ⟨u,ord,agree⟩ := orderMap all mv
  have step : OnePoint (r.n+1) P Q none := by
    refine ⟨Set.subset_univ _,r.closed,full,fun x _ => r.all_retained x,
      Set.mem_univ _,by simp [P],r.nonorder,?_⟩
    rintro (_|x) _
    · exact .inr (.inr rfl)
    · exact .inl (Set.mem_range_self x)
  obtain ⟨g,mg,keep,_⟩ := step.extend r.finiteLaws
    ((model_legalExtension_iff _ _).mpr L.extend) (Nat.succ_pos _) Set.finite_univ mv ord agree
  let w : Q := ⟨none,Set.mem_univ _⟩
  let z : Q := ⟨some r.p,Set.mem_univ _⟩
  have fix : g z = f r.p :=
    (keep ⟨some r.p,Set.mem_range_self _⟩).trans (hv _ r.p rfl)
  have par := (Restriction.parent_iff (r.n+1) (Subtype.val : Q → Option X) n w z).mpr
    ⟨by omega,(r.parent_iff _ none (some r.p)).mpr ⟨hn,rfl⟩⟩
  rw [eq_diagram rfl mg] at par
  exact ⟨g w,fix ▸ ((Restriction.parent_iff _ g n w z).mp par).2⟩

private theorem finiteLaws (L : ReductLaws M) (h : ℕ) : FiniteLaws h M MapBlockLaws where
  order := ⟨L.order.disjoint,L.order.typed,L.order.irrefl,L.order.trans,L.order.linear,
    L.order.threshold_mem,fun i _ => L.order.singleton i,fun i _ => L.order.increasing i⟩
  nodes := L.nodes
  weights := L.weights
  typing := L.typing
  tables := L.tables
  maps n _ _ := L.maps n
  mapWeights n _ _ := L.mapWeights n
  blocks n _ _ := L.blocks n

/-- The ancestor chain together with the named order positions is a
closed root. In particular no input tuple for a transfer is present. -/
private theorem root (L : ReductLaws M) {n : ℕ} {z : M} (nz : Node n z) :
    ∃ S : Set M, S.Finite ∧ z ∈ S ∧ ClosedThrough (n+2) S ∧
      (∀ x ∈ S, Retained (n+2) x) ∧ (∀ x ∈ S, ∀ i, ¬ Vertex i x) ∧
      ∀ x ∈ S, ¬ Node (n+1) x := by
  obtain ⟨p,eq,nd,par⟩ := L.ancestors n z nz
  let S := Set.range (fun i : Fin (n+1) => p i.val) ∪
    Set.range (fun i : Fin (n+3) => L.order.value i.val)
  have nodes (i x) (hx : x ∈ S) (h : Node i x) : i ≤ n ∧ x = p i := by
    rcases hx with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · have le := Nat.le_of_lt_succ j.isLt
      have same : i = j.val := by
        by_contra ne
        exact L.order.disjoint (.nodes i) (.nodes j.val) (by simpa using ne) _ h (nd _ le)
      exact same.symm ▸ And.intro le rfl
    · exact (L.order.disjoint (.nodes i) .order (by simp) _ h (L.order.value_mem _)).elim
  have no : ∀ x ∈ S, ∀ i, ¬ Vertex i x := by
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩) i
    · exact L.order.disjoint (.nodes j.val) (.vertices i) (by simp) _
        (nd _ (Nat.le_of_lt_succ j.isLt))
    · exact L.order.disjoint .order (.vertices i) (by simp) _ (L.order.value_mem _)
  refine ⟨S,(Set.finite_range _).union (Set.finite_range _),
    .inl ⟨⟨n,Nat.lt_succ_self _⟩,eq⟩,?_,?_,no,
    fun x hx h => (Nat.not_succ_le_self _) (nodes _ x hx h).1⟩
  · constructor
    · intro i _ x hx y h
      obtain ⟨le,rfl⟩ := nodes _ x hx (L.nodes.parent_typed i _ _ h).1
      exact .inl ⟨⟨i,by omega⟩,(L.nodes.parent i _ (nd _ le)).unique (par i le) h⟩
    · intro i _ _ w _ a ha y tr
      obtain ⟨_,_,_,input,_⟩ := (L.maps i).typed _ _ _ tr
      let j : Fin (width i) := ⟨0,Nat.mul_pos (NeZero.pos i) (Nat.factorial_pos _)⟩
      exact (no _ (ha (Set.mem_range_self j)) _ (input.2.1 j)).elim
    · exact fun i hi x h => .inr ⟨⟨i,by omega⟩,((L.order.threshold_iff _ _).mp h).symm⟩
    · intro i _ x hx y hy t sim
      obtain ⟨nx,ny,ne,_⟩ := L.nodes.similarity_typed i x y t sim
      exact (ne ((nodes i x hx nx).2.trans (nodes i y hy ny).2.symm)).elim
    · exact fun i _ x hx _ _ _ wt => (no _ hx i (L.weights.typed _ _ _ _ wt).1).elim
  · rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact .inr (.inl ⟨j.val,by omega,nd _ (Nat.le_of_lt_succ j.isLt)⟩)
    · exact .inl (L.order.value_mem _)

/-- S5 supplies a child of every node of the unmarked reduct. -/
theorem hasChildren (L : ReductLaws M) : HasChildren M := by
  intro n z nz
  obtain ⟨S,fin,mem,cl,ret,no,top⟩ := root L nz
  let f : S → M := Subtype.val
  let _ := (diagram (n+2) f).model
  let _ : Finite S := fin.to_subtype
  have same : Set.range f = S := Subtype.range_val
  let r : HighNode.Request S Empty := {
    n := n+1
    src := finiteLaws_of_finite (finiteLaws L _) Subtype.val_injective (same.symm ▸ cl)
    retained := fun x => (retained_iff _ f x).mpr (ret _ x.property)
    noVertex := fun i x h => no _ x.property i ((vertex_iff _ f i x).mp h).2
    p := ⟨z,mem⟩
    parent := by
      intro j e
      obtain rfl := Nat.succ.inj e
      exact (node_iff _ f _ _).mpr ⟨by omega,nz⟩
    v := Empty.elim
    inj := fun {x} => x.elim
    node := fun x => x.elim
    top := fun x h => (top _ x.property ((node_iff _ f _ _).mp h).2).elim
    d := Empty.elim
    ord := fun x => x.elim
    floor := fun x => x.elim
    bound := fun x => x.elim
    triple := fun x => x.elim }
  have m : (diagram (n+2) (id : S → S)).Matches f := by
    refine ⟨Subtype.val_injective,fun s a => ?_⟩
    exact ((rel_iff (n+2) f s.val.2 a).trans (and_iff_right s.property)).symm
  exact childOfRequest L r rfl f m

/-- The marks are the threshold balls centered on the chosen branch. -/
def branchMarks (L : ReductLaws M) (p : ℕ → M) (i : ℕ) (x : M) : Prop :=
  Node i x ∧ Close L.order i (p i) x

private theorem markLaws (L : ReductLaws M) {p : ℕ → M} (b : Branch p) :
    @MarkLaws M (Paint.model (L.branchMarks p)) := by
  apply @MarkLaws.mk M (Paint.model (L.branchMarks p)) <;>
    simp only [Paint.marked,Node,Paint.sort,Paint.threshold]
  · exact fun _ _ h => h.1
  · exact fun i => ⟨_,b.node i,.inl rfl⟩
  · intro i x y hx hy
    constructor
    · intro h
      rcases (hx.2.symm L.nodes).trans h.2 L.nodes with eq | ⟨z,hz,e⟩
      · exact .inl eq
      · exact .inr ⟨_,z,L.order.threshold_value _,hz,e⟩
    · intro h
      refine ⟨hy,hx.2.trans ?_ L.nodes⟩
      rcases h with e | ⟨t,z,ht,v,u⟩
      · exact .inl e
      · rw [(L.order.threshold_iff _ _).mp ht] at u
        exact .inr ⟨z,v,u⟩
  · intro i x y hx xy
    refine ⟨(L.nodes.parent_typed _ _ _ xy).2,?_⟩
    rcases hx.2.parent_strict L.nodes (b.parent i) xy with eq | ⟨t,sim,lt⟩
    · exact .inl eq
    · exact .inr ⟨t,sim,.inr lt⟩

/-- A branch gives a full model on the very same underlying reduct. -/
theorem paint_branch (L : ReductLaws M) {p : ℕ → M} (b : Branch p) :
    @Laws M (Paint.model (L.branchMarks p)) :=
  let C := L.branchMarks p
  @Laws.mk M (Paint.model C)
    (@LocalLaws.mk M (Paint.model C) (Paint.order C L) (Paint.nodes C L) (L.markLaws b)
      (Paint.weights C L) (Paint.typing C L) (Paint.tables C L) (Paint.maps C L))
    (Paint.mapWeights C L) (Paint.blocks C L) (Paint.extension C L)

end VCSimpler.FO.Auxiliary.Construction.ReductLaws

namespace VCSimpler.FO.Auxiliary.Construction.Paint

open FirstOrder FirstOrder.Language

/-- A second assignment of marks forgets the temporary first assignment. -/
theorem model_model {M : Type} [lang.Structure M] (C D : ℕ → M → Prop) :
    @model M (model C) D = model D := by
  classical
  apply FirstOrder.Language.Structure.ext
  · rfl
  · funext k r v
    match k with
    | 1 =>
      let i := r.val.1 - 1
      change (if r = markSymbol i then D i (v 0) else
        if r = markSymbol i then C i (v 0) else Structure.RelMap r v) =
          (if r = markSymbol i then D i (v 0) else Structure.RelMap r v)
      split <;> simp_all
    | 0 | _+2 => rfl

end VCSimpler.FO.Auxiliary.Construction.Paint
