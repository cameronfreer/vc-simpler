module

public import VCSimpler.FO.AuxiliaryUnmarked
public import VCSimpler.FO.AuxiliaryHighNode

/-! # Node existence from the unmarked extension scheme -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language Restriction

variable {M : Type} [lang.Structure M]

/-- The unmarked axioms before adjoining the node existence sentences. -/
noncomputable def unmarkedTheory : lang.Theory :=
  orderTheory ∪ nodeTheory ∪ weightTheory ∪ rowTypingTheory ∪ tableTheory admitted ∪
    mapTheory ∪ mapWeightTheory ∪ mapBlockTheory ∪ legalExtensionTheory MapBlockLaws

/-- S5 adds the new top node. The old match already specifies every order point. -/
private theorem realizeNode {X : Type} [Finite X] [lang.Structure X]
    (s5 : M ⊨ legalExtensionTheory MapBlockLaws) (r : HighNode.Request X Empty)
    (f : X → M) (m : (diagram (r.n+1) (id : X → X)).Matches f) :
    ∃ w : M, Node r.n w := by
  let _ := r.model
  let P := Set.range (some : X → Option X)
  let Q : Set (Option X) := Set.univ
  have old : (diagram (r.n+1) (some : X → Option X)).Matches f :=
    ⟨m.1, fun s a => (m.2 s a).trans (r.old s.val.2 a).symm⟩
  obtain ⟨v,mv,_⟩ := reindex_match (Option.some_injective X) old
    (g := (Subtype.val : P → Option X)) Subtype.val_injective (by rw [Subtype.range_val])
  have all : ∀ x : Option X, InOrder x → x ∈ P := by
    rintro (_|x) hx
    · exact (r.nonorder hx).elim
    · exact Set.mem_range_self x
  let j : {x : Option X // InOrder x} → P := fun a => ⟨a.val,all _ a.property⟩
  have eq := eq_diagram rfl mv
  have ord : OrderMatchThrough (r.n+1) (v ∘ j) := by
    refine ⟨mv.1.comp (fun _ _ e => Subtype.ext (congrArg (Subtype.val : P → Option X) e)),
      ?_, ?_, ?_⟩
    · intro x
      have a := (inOrder_iff (r.n+1) (Subtype.val : P → Option X) (j x)).mpr x.property
      rw [eq] at a
      exact (inOrder_iff _ v _).mp a
    · intro x y
      rw [Function.comp_apply,Function.comp_apply,← below_iff (r.n+1) v,← eq]
      exact below_iff _ Subtype.val _ _
    · intro i hi x
      have t := threshold_iff (r.n+1) v i (j x)
      rw [← eq,Restriction.threshold_iff] at t
      exact (and_iff_right hi).symm.trans (t.symm.trans (and_iff_right hi))
  have full : ClosedThrough (r.n+1) Q := by
    constructor <;> intros <;> first | exact Set.subset_univ _ | exact Set.mem_univ _
  have step : OnePoint (r.n+1) P Q none := by
    refine ⟨Set.subset_univ _,r.closed,full,fun x _ => r.all_retained x,
      Set.mem_univ _,by simp [P],r.nonorder,?_⟩
    rintro (_|x) _
    · exact .inr (.inr rfl)
    · exact .inl (Set.mem_range_self x)
  obtain ⟨g,mg,_⟩ := step.extend r.finiteLaws s5 (Nat.succ_pos _) Set.finite_univ mv ord
    (fun _ _ => rfl)
  let w : Q := ⟨none, Set.mem_univ _⟩
  exact ⟨g w, mg.inSort ((node_iff (r.n+1) (Subtype.val : Q → Option X) r.n w).mpr
    ⟨Nat.lt_succ_self _, (r.node_iff _ _).mpr rfl⟩)⟩

/-- For the first node take only thresholds. Later include the proposed parent
and its ancestors, so the new level is still empty in the root. -/
private theorem addNode (o : OrderLaws M) {n : ℕ} (src : FiniteLaws (n+1) M MapBlockLaws)
    (s5 : M ⊨ legalExtensionTheory MapBlockLaws) (z : M)
    (base : n = 0 → z = o.value 0) (prev : ∀ i, n = i+1 → Node i z) :
    ∃ w : M, Node n w := by
  let N := {x : M | ∃ i < n, Ancestor i x (n-1) z}
  let S := N ∪ Set.range (fun i : Fin (n+2) => o.value i.val)
  have fin : N.Finite := by
    apply (FiniteClosure.nodes_finite src.nodes n (Set.finite_singleton z)).subset
    rintro x ⟨i,hi,a⟩
    exact ⟨n-1,by omega,z,rfl,prev _ (by omega),i,a⟩
  have mem : z ∈ S := by
    by_cases h : n = 0
    · exact .inr ⟨0,(base h).symm⟩
    · exact .inl ⟨n-1,by omega,.refl (prev _ (by omega))⟩
  have chain (i x) (hx : x ∈ S) (nx : Node i x) : i < n ∧ Ancestor i x (n-1) z := by
    rcases hx with ⟨j,hj,a⟩ | ⟨j,rfl⟩
    · obtain rfl : i = j := by
        by_contra ne
        exact o.disjoint (.nodes i) (.nodes j) (by simpa using ne) _ nx a.node
      exact ⟨hj,a⟩
    · exact (o.disjoint (.nodes i) .order (by simp) _ nx (o.value_mem _)).elim
  have no : ∀ x ∈ S, ∀ i, ¬ Vertex i x := by
    rintro _ (⟨j,_,a⟩|⟨j,rfl⟩) i
    · exact o.disjoint (.nodes j) (.vertices i) (by simp) _ a.node
    · exact o.disjoint .order (.vertices i) (by simp) _ (o.value_mem _)
  have cl : ClosedThrough (n+1) S := by
    constructor
    · intro i _ x hx y par
      obtain ⟨nx,ny⟩ := src.nodes.parent_typed _ _ _ par
      obtain ⟨lt,a⟩ := chain _ _ hx nx
      exact .inl ⟨i,by omega,((Ancestor.refl ny).step par).trans a⟩
    · intro i _ hi w _ a ha y tr
      obtain ⟨_,_,_,input,_⟩ := (src.maps i hi).typed _ _ _ tr
      let j : Fin (width i) := ⟨0,Nat.mul_pos (NeZero.pos i) (Nat.factorial_pos _)⟩
      exact (no _ (ha (Set.mem_range_self j)) _ (input.2.1 j)).elim
    · exact fun i hi x t => .inr ⟨⟨i,by omega⟩,((o.threshold_iff _ _).mp t).symm⟩
    · intro i _ x hx y hy t sim
      obtain ⟨nx,ny,ne,_⟩ := src.nodes.similarity_typed _ _ _ _ sim
      obtain ⟨lt,a⟩ := chain i x hx nx
      exact (ne ((src.nodes.existsUnique_ancestor a.le (prev _ (by omega))).unique
        a (chain i y hy ny).2)).elim
    · exact fun i _ x hx _ _ _ wt => (no _ hx i (src.weights.typed _ _ _ _ wt).1).elim
  have ret : ∀ x ∈ S, Retained (n+1) x := by
    rintro _ (⟨j,hj,a⟩|⟨j,rfl⟩)
    · exact .inr (.inl ⟨j,by omega,a.node⟩)
    · exact .inl (o.value_mem _)
  let f : S → M := Subtype.val
  let _ : Finite S := (fin.union (Set.finite_range _)).to_subtype
  let _ := (diagram (n+1) f).model
  let r : HighNode.Request S Empty := {
    n := n
    src := finiteLaws_of_finite src Subtype.val_injective (by rw [Subtype.range_val]; exact cl)
    retained := fun x => (retained_iff _ f x).mpr (ret _ x.property)
    noVertex := fun i x h => no _ x.property i ((vertex_iff _ f i x).mp h).2
    p := ⟨z,mem⟩
    parent := fun j e => (node_iff _ f _ _).mpr ⟨by omega,prev j e⟩
    v := Empty.elim, inj := fun {x} => x.elim, node := fun x => x.elim
    top := fun x h => (lt_irrefl n (chain n _ x.property ((node_iff _ f _ _).mp h).2).1).elim
    d := Empty.elim, ord := fun x => x.elim, floor := fun x => x.elim
    bound := fun x => x.elim, triple := fun x => x.elim }
  exact realizeNode s5 r f ⟨Subtype.val_injective, fun s a =>
    ((rel_iff (n+1) f s.val.2 a).trans (and_iff_right s.property)).symm⟩

/-- The unmarked axioms already populate every level by S5. -/
theorem reductLaws_of_unmarked (h : M ⊨ unmarkedTheory) : ReductLaws M := by
  simp only [unmarkedTheory, Theory.model_union_iff, model_order_iff, model_node_iff,
    model_weight_iff, model_rowTyping_iff, model_table_iff, model_map_iff,
    model_mapWeight_iff, model_mapBlock_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨o,n⟩,w⟩,t⟩,b⟩,m⟩,mw⟩,mb⟩,s5⟩ := h
  have src (k : ℕ) : FiniteLaws k M MapBlockLaws :=
    ⟨⟨o.disjoint,o.typed,o.irrefl,o.trans,o.linear,o.threshold_mem,
      fun i _ => o.singleton i,fun i _ => o.increasing i⟩,
      n,w,t,b,fun i _ _ => m i,fun i _ _ => mw i,fun i _ _ => mb i⟩
  refine ⟨o,n,w,t,b,m,mw,mb,(model_legalExtension_iff _ _).mp s5,?_⟩
  intro i
  induction i with
  | zero => exact addNode o (src 1) s5 (o.value 0) (fun _ => rfl) (by intros; omega)
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    exact addNode o (src (i+2)) s5 z (by intros; omega) (by rintro j e; rwa [← Nat.succ.inj e])

end VCSimpler.FO.Auxiliary.Construction
