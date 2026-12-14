module

public import VCSimpler.FO.AuxiliaryPathStepModel

/-! # One step of the path realizing a prescribed system -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PathStep

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset UnsignedCode
open TableCode (mask)

variable {M : Type} [lang.Structure M] [DecidableEq M] {n k m : ℕ} [NeZero n]
  {l : Auxiliary.Laws M} {p : Data (Fin k)}

open FiniteClosure Survival

variable (D : Block l n p) (E : Block l (n+1) p) {z : M}

omit [DecidableEq M] in
private theorem index_eq {i j : ℕ} {x : M} (l : Auxiliary.Laws M)
    (a : Node i x) (b : Node j x) : i = j := by
  by_contra e
  exact l.order.disjoint (.nodes i) (.nodes j) (by simpa using e) x a b

/-- Closing the chosen vertices and the old parent adds no selector at n. -/
theorem root (hz : Node (n-1) z) (F : Finset M) :
    ∃ P : Set M, P.Finite ∧ ClosedThrough (n+1) P ∧ (∀ x ∈ P, Retained (n+1) x) ∧
      (∀ x ∈ P, ¬ Node n x) ∧ z ∈ P ∧ (↑(univ.biUnion D.edge) : Set M) ⊆ P ∧
      (↑(univ.biUnion E.edge) : Set M) ⊆ P ∧ (∀ x ∈ F, Vertex (n-1) x → x ∈ P) := by
  let S : Set M := insert z ((↑(univ.biUnion D.edge) : Set M) ∪
    (↑(univ.biUnion E.edge) : Set M) ∪ (↑F ∩ {x | Vertex (n-1) x}))
  have fin : S.Finite := (((finite_toSet _).union (finite_toSet _)).union
    (F.finite_toSet.inter_of_left _)).insert _
  have classify (x) (hx : x ∈ S) : x = z ∨ Vertex (n-1) x ∨ Vertex n x := by
    rcases hx with rfl | (a|a) | a
    · exact .inl rfl
    · exact .inr (.inl (D.vertices x a))
    · exact .inr (.inr (E.vertices x a))
    · exact .inr (.inl a.2)
  have keep : ∀ x ∈ S, Retained (n+1) x := by
    intro x hx
    rcases classify x hx with rfl|a|a
    · exact .inr (.inl ⟨_,by omega,hz⟩)
    · exact .inr (.inr ⟨_,by omega,a⟩)
    · exact .inr (.inr ⟨_,Nat.lt_succ_self _,a⟩)
  have sub := subset_carrier (n+1) S
  refine ⟨_,carrier_finite l.toLocalLaws (n+1) fin,carrier_closed l.toLocalLaws _ _,
    carrier_retained l.toLocalLaws keep,?_,sub (Set.mem_insert _ _),
    fun _ a => sub (.inr (.inl (.inl a))),fun _ a => sub (.inr (.inl (.inr a))),
    fun _ a b => sub (.inr (.inr ⟨a,b⟩))⟩
  intro x hx nx
  obtain ⟨j,_,y,hy,ny,i,a⟩ := carrier_node l.toLocalLaws (Nat.lt_succ_self _) hx nx
  have ji := a.le
  have eq := index_eq l nx a.node
  rcases classify y hy with rfl|u|u
  · have := index_eq l ny hz
    have := NeZero.ne n
    omega
  · exact l.order.disjoint (.nodes j) (.vertices _) (by simp) _ ny u
  · exact l.order.disjoint (.nodes j) (.vertices _) (by simp) _ ny u

/-- Applies to the root alone and to its extension by one selector. -/
theorem closed {P Q : Set M} (c : ClosedThrough (n+1) P) (mem : z ∈ P)
    (outputs : (↑(univ.biUnion E.edge) : Set M) ⊆ P) (sub : P ⊆ Q)
    (old : ∀ x ∈ Q, ¬ Node n x → x ∈ P)
    (one : ∀ x ∈ Q, ∀ y ∈ Q, Node n x → Node n y → x = y) :
    @ClosedThrough M (model D E z) (n+1) Q := by
  have vert {i : ℕ} {x : M} (hx : x ∈ Q) (v : Vertex i x) : x ∈ P :=
    old _ hx fun a => l.order.disjoint (.nodes n) (.vertices i) (by simp) _ a v
  refine @ClosedThrough.mk M (model D E z) (n+1) Q ?_ ?_ ?_ ?_ ?_
  · intro i hi x hx y a
    rw [par] at a
    split at a
    · exact a.2.symm ▸ sub mem
    · next e =>
      have nx := (l.nodes.parent_typed _ _ _ a).1
      exact sub (c.parent i hi _ (old _ hx fun u => e (index_eq l nx u)) _ a)
  · intro i nz hi x hx a ha y h
    by_cases e : i = n
    · subst i
      obtain ⟨_,_,⟨j,_,r⟩|⟨_,rfl⟩⟩ := (tr_new D E z _ _ _).mp h
      · rw [← range_image,r]
        exact (coe_subset.mpr (subset_biUnion_of_mem _ (mem_univ _))).trans (outputs.trans sub)
      · rintro _ ⟨_,rfl⟩
        exact hx
    · have t := (tr_old D E z e _ _ _).mp h
      obtain ⟨_,nx,_,sa,_⟩ := (l.maps _).typed _ _ _ t
      apply Set.Subset.trans _ sub
      refine c.transfer i hi _ (old _ hx fun u => e (index_eq l nx u)) a ?_ y t
      rintro _ ⟨j,rfl⟩
      exact vert (ha (Set.mem_range_self _)) (sa.2.1 j)
  · exact fun i hi _ ht => sub (c.threshold i hi _ ht)
  · intro i hi x hx y hy u a
    obtain ⟨nx,ny,ne,_⟩ := l.nodes.similarity_typed _ _ _ _ a
    by_cases e : i = n
    · subst i; exact (ne (one _ hx _ hy nx ny)).elim
    exact sub (c.similarity i hi _ (old _ hx fun t => e (index_eq l nx t))
      _ (old _ hy fun t => e (index_eq l ny t)) _ a)
  · intro i hi x hx y hy u a
    obtain ⟨vx,vy,_⟩ := l.weights.typed _ _ _ _ a
    exact sub (c.weight i hi _ (vert hx vx) _ (vert hy vy) _ a)

/-- Insert a child with prescribed action between two copies of one
block. Every edge supported on F outside the source copy is killed. -/
theorem install (hz : Node (n-1) z) (F : Finset M)
    (light : LightSet n (↑(univ.biUnion E.edge) : Set M)) :
    ∃ w, Parent (n-1) w z ∧ Node n w ∧
      (∀ i, Moves n w (D.edge i) (E.edge i)) ∧
      ∀ A ⊆ F, (∀ i, A ≠ D.edge i) → ∀ B, ¬ Moves n w A B := by
  obtain ⟨P,fin,c,keep,off,mem,src,dst,extra⟩ := root D E hz F
  obtain ⟨w,hw⟩ := l.marks.nonempty n
  have nw := l.marks.typed _ _ hw
  have fresh : w ∉ P := fun a => off _ a nw
  have notOrd := l.order.disjoint (.nodes n) .order (by simp) w nw
  let Q := insert w P
  have top (x : M) (hx : x ∈ Q) (nx : Node n x) : x = w :=
    (Set.mem_insert_iff.mp hx).resolve_right fun a => off _ a nx
  have old (x : M) (hx : x ∈ Q) (ne : ¬ Node n x) : x ∈ P :=
    (Set.mem_insert_iff.mp hx).resolve_left fun e => ne (e.symm ▸ nw)
  have cp := closed D E c mem dst (Set.Subset.refl P) (fun _ h _ => h)
    (fun _ a _ _ b _ => (off _ a b).elim)
  have cq := closed D E c mem dst (Set.subset_insert w P) old
    (fun _ a _ b u v => (top _ a u).trans (top _ b v).symm)
  have retained : ∀ x ∈ Q, @Retained M (model D E z) (n+1) x := by
    rintro x (rfl|h)
    · exact .inr (.inl ⟨n,Nat.lt_succ_self _,nw⟩)
    · exact keep _ h
  have mt : (@Restriction.diagram M P (model D E z) (n+1) Subtype.val).Matches
      (Subtype.val : P → M) := by
    refine ⟨Subtype.val_injective,fun r v => ?_⟩
    exact (unchanged D E z r.val.2 (Subtype.val ∘ v) fun j => off _ (v j).property).symm
  obtain ⟨g,mg,ag⟩ := @Auxiliary.Laws.extend_insert M M (model D E z) _ (n+1) P w
    Subtype.val l (Nat.succ_pos _) (laws D E z hz light) fin cp cq retained fresh notOrd mt
  let new : Q := ⟨w,Set.mem_insert _ _⟩
  let prev (x : M) (a : x ∈ P) : Q := ⟨x,Set.mem_insert_of_mem _ a⟩
  have fixed (x : M) (a : x ∈ P) : g (prev x a) = x := ag ⟨x,a⟩
  have le := Nat.sub_add_cancel (NeZero.pos n)
  have par' : Parent (n-1) (g new) z := by
    have memp : (⟨2,parentSymbol (n-1)⟩ : Σ j, lang.Relations j) ∈ unmarkedSymbols (n+1) :=
      (mem_unmarkedSymbols _ _).mpr ⟨show n-1+2 ≤ n+1 by omega,by intro e; cases e⟩
    have pair (f : Q → M) : f ∘ ![new,prev z mem] = ![f new,f (prev z mem)] := by
      funext i; fin_cases i <;> rfl
    have test := mg.2 ⟨_,memp⟩ ![new,prev z mem]
    change RelMap (parentSymbol (n-1)) (g ∘ ![new,prev z mem]) ↔
      (model D E z).RelMap (parentSymbol (n-1)) (Subtype.val ∘ ![new,prev z mem]) at test
    rw [pair,pair,fixed z mem] at test
    exact test.mpr ((par D E z _ w z).mpr (by rw [ite_eq_left le]; exact ⟨nw,rfl⟩))
  have carry (a : Fin (width n) → Q) (y : Fin (width (n+1)) → Q)
      (h : action D E w (Subtype.val ∘ a) (Subtype.val ∘ y)) :
      transfer n (g new) (g ∘ a) (g ∘ y) := by
    have sym := (transferSymbol_mem_iff (n+1) n).mpr (Nat.lt_succ_self _)
    apply (MapClause.realize_atom n g new a y).mp
    apply (mg.2 ⟨_,sym⟩ (transferPack n new a y)).mpr
    exact (@MapClause.realize_atom Q M (model D E z) n _ Subtype.val new a y).mpr
      ((tr_new _ _ _ _ _ _).mpr h)
  refine ⟨g new,par',le ▸ (l.nodes.parent_typed _ _ _ par').1,?_,?_⟩
  · intro i
    obtain ⟨a,ha⟩ := D.listing i
    obtain ⟨y,hy⟩ := E.listing i
    have sa : Set.range a ⊆ P := (sub_image a).mp
      (ha.le.trans (subset_biUnion_of_mem _ (mem_univ i))) |>.trans src
    have sy : Set.range y ⊆ P := (sub_image y).mp
      (hy.le.trans (subset_biUnion_of_mem _ (mem_univ i))) |>.trans dst
    let b := fun j => prev (a j) (sa (Set.mem_range_self j))
    let r := fun j => prev (y j) (sy (Set.mem_range_self j))
    have tr := carry b r ⟨nw,D.edgeAt ha,.inl ⟨i,ha,hy⟩⟩
    have ea : g ∘ b = a := funext fun j => fixed _ (sa (Set.mem_range_self j))
    have ey : g ∘ r = y := funext fun j => fixed _ (sy (Set.mem_range_self j))
    rw [ea,ey] at tr
    exact ⟨a,y,((l.maps n).defined_iff l.order).mpr ⟨tr,listed l (E.edgeAt hy)⟩,ha,hy⟩
  · rintro A sub outside B ⟨a,y,t,ha,_⟩
    have sa := source l t
    have inside : Set.range a ⊆ (F : Set M) := (sub_image a).mp (ha.le.trans sub)
    let b := fun j => prev (a j) (extra _ (inside (Set.mem_range_self j)) (sa.2.1 j))
    have tr := carry b (fun _ => new) ⟨nw,sa.1,.inr ⟨fun i e => outside i (ha.symm.trans e),rfl⟩⟩
    have ea : g ∘ b = a := funext fun j =>
      fixed _ (extra _ (inside (Set.mem_range_self j)) (sa.2.1 j))
    rw [ea] at tr
    obtain ⟨_,eq⟩ := (l.maps n).unique _ _ _ _ tr t.1
    exact t.2 eq

variable {U : Finset M} {q : Data (Fin m)}

/-- Use an already realized copy of the target block. The old block
and the initial support on which to kill all extra edges may overlap. -/
theorem child_on_copy (l : Auxiliary.Laws M) (hz : Node (n-1) z)
    (B : DecodedBlock l.toLocalLaws n U) (F : Finset M)
    (e : UnsignedCode.Embedding B.p q) {S : Set M} {d : M} {s : Fin m → Finset M}
    (copy : DisjointBlock.Isolated l (n+1) S d q s) :
    ∃ w, Parent (n-1) w z ∧ Node n w ∧
      (∀ i, Moves n w (B.edge i).val (s (e i))) ∧
      ∀ A ⊆ F, (∀ i, A ≠ (B.edge i).val) → ∀ C, ¬ Moves n w A C :=
  install (Block.ofDecoded l B) (Block.ofIsolated (copy.restrict e)) hz F (copy.restrict e).light

/-- A fresh copy and the next node. The index map is exactly the given
embedding. No inhabitedness of either data set is needed. -/
theorem exists_child_on (l : Auxiliary.Laws M) (hz : Node (n-1) z)
    (B : DecodedBlock l.toLocalLaws n U) (F : Finset M)
    (e : UnsignedCode.Embedding B.p q) (hp : Admissible q) (bound : m ≤ n+1)
    {S : Set M} (fin : S.Finite) {d : M} (above : Below (l.order.value (n+1)) d) :
    ∃ s w, DisjointBlock.Isolated l (n+1) S d q s ∧ Parent (n-1) w z ∧ Node n w ∧
      (∀ i, Moves n w (B.edge i).val (s (e i))) ∧
      ∀ A ⊆ F, (∀ i, A ≠ (B.edge i).val) → ∀ C, ¬ Moves n w A C := by
  obtain ⟨s,copy⟩ := DisjointBlock.exists_isolated l (n+1) hp bound fin above
  obtain ⟨w,hw⟩ := child_on_copy l hz B F e copy
  exact ⟨s,w,copy,hw⟩

/-- The survival step for one scheduled edge A. An absent current
image may be represented by the empty set. -/
theorem exists_child (l : Auxiliary.Laws M) (hz : Node (n-1) z)
    (B : DecodedBlock l.toLocalLaws n U) (A : Finset M)
    (e : UnsignedCode.Embedding B.p q) (hp : Admissible q) (bound : m ≤ n+1) :
    ∃ s w, DisjointBlock.Isolated l (n+1) (↑(U ∪ A) : Set M) (l.order.value (n+2)) q s ∧
      Parent (n-1) w z ∧ Node n w ∧
      (∀ i, Moves n w (B.edge i).val (s (e i))) ∧
      ((∀ i, A ≠ (B.edge i).val) → ∀ C, ¬ Moves n w A C) := by
  obtain ⟨s,w,h,par,nw,mv,kill⟩ := exists_child_on l hz B A e hp bound
    (U ∪ A).finite_toSet (l.order.value_lt (Nat.lt_succ_self _))
  exact ⟨s,w,h,par,nw,mv,kill A (Finset.Subset.refl _)⟩

/-- A starting presentation with the specified numbering. -/
theorem Block.start (l : Auxiliary.Laws M) (hp : Admissible p) (bound : k ≤ n) :
    Nonempty (Block l n p) := by
  obtain ⟨s,h⟩ := DisjointBlock.exists_isolated l n hp bound Set.finite_empty
    (l.order.value_lt (Nat.lt_succ_self _))
  exact ⟨Block.ofIsolated h⟩

/-- The form for iterating the construction. The scheduled support A
may have no listing. Whenever it has a defined output it must already
be one of the selected source edges. -/
theorem Block.step (hz : Node (n-1) z) (A : Finset M)
    (e : UnsignedCode.Embedding p q) (hp : Admissible q) (bound : m ≤ n+1) :
    ∃ (w : M) (B : Block l (n+1) q), Parent (n-1) w z ∧ Node n w ∧
      (∀ i, Moves n w (D.edge i) (B.edge (e i))) ∧
      ∀ y, Moves n w A y → ∃ i, D.edge i = A := by
  obtain ⟨s,h⟩ := DisjointBlock.exists_isolated l (n+1) hp bound Set.finite_empty
    (l.order.value_lt (Nat.lt_succ_self _))
  obtain ⟨w,par,nw,mv,kill⟩ :=
    install D (Block.ofIsolated (h.restrict e)) hz A (h.restrict e).light
  refine ⟨w,Block.ofIsolated h,par,nw,mv,?_⟩
  intro y t
  by_contra outside
  exact kill A (Finset.Subset.refl _) (fun i eq => outside ⟨i,eq.symm⟩) y t

/-- Convert the absence of a move on an actual listed edge to the
undefined tuple of S4. -/
theorem undefined (l : Auxiliary.Laws M) {w : M} (hw : Node n w)
    {a : Fin (width n) → M} (ha : MapClause.EdgeAt n a (l.order.value 1))
    (kill : ∀ B, ¬ Moves n w (univ.image a) B) :
    transfer n w a (fun _ => w) := by
  apply ((l.maps n).undefined_iff l.order ⟨hw,l.order.threshold_value _,ha⟩).mpr
  rintro ⟨y,t,listed⟩
  exact kill _ ⟨a,y,((l.maps n).defined_iff l.order).mpr ⟨t,listed⟩,rfl,rfl⟩

/-- An empty source requires no supplied embedding.
All listed edges on the selected support have undefined output. -/
theorem exists_child_empty (l : Auxiliary.Laws M) (hz : Node (n-1) z)
    (B : DecodedBlock l.toLocalLaws n U) (empty : B.k = 0) (F : Finset M)
    (hp : Admissible q) (bound : m ≤ n+1) :
    ∃ s w, DisjointBlock.Isolated l (n+1) (↑(U ∪ F) : Set M) (l.order.value (n+2)) q s ∧
      Parent (n-1) w z ∧ Node n w ∧
      ∀ a, univ.image a ⊆ F → MapClause.EdgeAt n a (l.order.value 1) →
        transfer n w a (fun _ => w) := by
  have none (i : Fin B.k) : False := Nat.not_lt_zero i.val (empty ▸ i.isLt)
  have zero (C : Finset (Fin B.k)) : C = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun i => (none i).elim
  let f : Fin B.k ↪ Fin m := ⟨fun i => (none i).elim,fun {i} => (none i).elim⟩
  let e : UnsignedCode.Embedding B.p q := {
    toEmbedding := f
    image_part := by rw [zero univ,map_empty]; exact hp.laws.empty
    part := fun C => by
      rw [zero C,map_empty]
      exact iff_of_true B.admissible.laws.empty hp.laws.empty
    grade := fun C => by rw [zero C,map_empty,q.empty,B.p.empty]
    row := fun _ i => (none i).elim }
  obtain ⟨s,w,h,par,nw,_,kill⟩ := exists_child_on l hz B F e hp bound
    (U ∪ F).finite_toSet (l.order.value_lt (Nat.lt_succ_self _))
  exact ⟨s,w,h,par,nw,fun a sub ha => undefined l nw ha (kill _ sub fun i => (none i).elim)⟩

end VCSimpler.FO.Auxiliary.PathStep
