module

public import VCSimpler.FO.FaceWeightFull
public import VCSimpler.FO.AuxiliaryMixed

/-! # Map laws on a one-point paste over an arbitrary old carrier

For a fixed level m we read the old diagram through m+1. If an input
belongs to both placements, the request's root already contains the
selector and the input vertices. Closure of the root puts all request
outputs in the old carrier. For mixed inputs we use the diagonal row
of whichever placement supplies it, even at the request's top level.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder Construction Restriction MapClause
open Construction.Paste (CommonInput)
open UnsignedCode.ForRule (pack tableSymbol)

variable {A M : Type} [lang.Structure A] [lang.Structure M] {f : A → M}
  {I U X : Type} [Finite I] [Finite U] [Finite X]
  {q : ExtensionRequest I U X} {g : (U ⊕ X) ⊕ Unit → M}

/-- The transfer clause of the paste. An active mixed input has just
the undefined output, the constant tuple at the selector. -/
abbrev TransferRule (f : A → M) (q : ExtensionRequest I U X)
    (g : (U ⊕ X) ⊕ Unit → M) (o : OrderLaws M) : Prop :=
  ∀ m [NeZero m] z a b, transfer m z a b ↔
    FromSide f (transferSymbol m) (transferPack m z a b) ∨
    (letI := q.full.model
     FromSide g (transferSymbol m) (transferPack m z a b)) ∨
    (Active m z a (o.value 1) ∧ ¬ CommonInput f z a ∧ ¬ CommonInput g z a ∧
      b = fun _ => z)

omit [Finite I] [Finite U] [Finite X] in
theorem TransferRule.sides {o : OrderLaws M} (tr : TransferRule f q g o) :
    ∀ n [NeZero n], FromPieces n f q g := by
  intro n nz z a b d
  rcases (tr n z a b).mp d.1 with left | right | ⟨_,_,_,eq⟩
  · exact .inl left
  · exact .inr right
  · exact (d.2 eq).elim

namespace StepMaps

variable {n k : ℕ} [NeZero n] {z : M} {a : Fin (width n) → M}
  {y : Fin (width (n+1)) → M}

/-- In the mixed case only S3 on one edge is needed. In particular,
we can use this argument when the source has no map law at n. -/
private theorem diagonal (src : FiniteLaws k A MapBlockLaws) (nk : n ≤ k)
    {t : A} {b : Fin (width n) → A} (ht : Threshold 1 t) (edge : EdgeAt n b t) :
    Listed n b t ∧ ∀ σ : Equiv.Perm (Fin (width n)), EdgeAt n (b ∘ σ) t := by
  classical
  have th (i : Fin (n+1)) : ∃ u : A, Threshold i.val u :=
    (src.order.singleton i.val ((Nat.le_of_lt_succ i.isLt).trans nk)).exists
  choose u hu using th
  have one : u (first n) = t :=
    (src.order.singleton 1 ((NeZero.pos n).trans_le nk)).unique (hu (first n)) ht
  have row : Row n (fun _ => b) (u (first n)) (u (first n)) := by rw [one]; exact edge
  have ty := src.typing n _ _ _ row
  have inj := (src.tables.edges hu ty.vertex (ty.light _ (hu 0))
    (i := first n) (j := first n) row 0).1
  refine ⟨⟨edge,ty.vertex 0,inj⟩,fun σ => ?_⟩
  have light : Light (n-1) b (u 0) :=
    ⟨ty.vertex 0,fun i j ne => ty.light _ (hu 0) 0 i 0 j (inj.ne ne)⟩
  have bound : width n ≤ (n+1) * width n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨_,_,_,_,_,_,_,_,_,read⟩ := src.tables n _ bound b u hu light
  obtain ⟨c,hc,values⟩ := (read (fun _ => id) (first n) (first n)).mp row
  rw [← one]
  refine (read (fun _ => σ) (first n) (first n)).mpr ⟨c,fun i => ?_,values⟩
  rw [← hc i,Finset.image_univ_equiv,Finset.image_id]

private theorem diagonal_piece (piece : Construction.Piece k f) (nk : n ≤ k) {t : M}
    (ht : Threshold 1 t) (edge : EdgeAt n a t)
    (source : FromSide f (tableSymbol .factorial n)
      (pack .factorial (n := n) (fun _ => a) t t)) :
    Listed n a t ∧ ∀ σ : Equiv.Perm (Fin (width n)), EdgeAt n (a ∘ σ) t := by
  obtain ⟨b,u,_,eq,rfl,_,_⟩ := FromSide.row source
  have ea : a = f ∘ b 0 := congrFun eq 0
  subst a
  let _ := (diagram k f).model
  have th : Threshold 1 u :=
    (threshold_iff k f _ _).mpr ⟨(NeZero.pos n).trans_le nk,ht⟩
  obtain ⟨listed,perm⟩ := diagonal piece.finite nk th ((edge_iff nk f (b 0) u).mpr edge)
  exact ⟨(listed_iff nk piece.inj _ _).mp listed,
    fun σ => (edge_iff nk f (b 0 ∘ σ) u).mp (perm σ)⟩

/-- The four obligations at one input can be discharged on a single
piece whenever the ambient relation has no outputs outside it. -/
private structure AtInput (n : ℕ) [NeZero n] (z : M) (a : Fin (width n) → M) : Prop where
  typed : ∀ y, transfer n z a y → ∃ t, Typed n z a y t
  perm : ∀ y, transfer n z a y →
    ∀ (σ : Equiv.Perm (Fin (width n))) (τ : Equiv.Perm (Fin (width (n+1)))),
      transfer n z (a ∘ σ) (y ∘ τ)
  unique : ∀ y r, transfer n z a y → transfer n z a r →
    ∃ τ : Equiv.Perm (Fin (width (n+1))), r = y ∘ τ
  total : ∀ t, Active n z a t → ∃ y, transfer n z a y

private theorem in_piece {D : Type} {j : D → M} (piece : Construction.Piece k j)
    (o : OrderLaws M) (nk : n < k) (inside : CommonInput j z a)
    (outputs : ∀ y, transfer n z a y → Set.range y ⊆ Set.range j) : AtInput n z a := by
  obtain ⟨⟨w,rfl⟩,sub⟩ := inside
  obtain ⟨b,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp sub
  let _ := (diagram k j).model
  have laws := piece.finite.maps n nk
  have lift (y) (tr : transfer n (j w) (j ∘ b) y) :
      ∃ c, y = j ∘ c ∧ transfer n w b c := by
    obtain ⟨c,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp (outputs y tr)
    exact ⟨c,rfl,(transfer_iff k j n w b c).mpr ⟨nk,tr⟩⟩
  constructor
  · intro y tr
    obtain ⟨c,rfl,hc⟩ := lift y tr
    obtain ⟨t,nw,ht,hb,out⟩ := laws.typed _ _ _ hc
    refine ⟨j t,((node_iff k j _ _).mp nw).2,((threshold_iff k j _ _).mp ht).2,
      (listed_iff nk.le piece.inj b t).mp hb,?_⟩
    rcases out with eq | listed
    · exact .inl (funext fun i => congrArg j (congrFun eq i))
    · exact .inr ((listed_iff (Nat.succ_le_of_lt nk) piece.inj _ _).mp listed)
  · intro y tr σ τ
    obtain ⟨c,rfl,hc⟩ := lift y tr
    exact ((transfer_iff k j n w (b ∘ σ) (c ∘ τ)).mp (laws.perm _ _ _ hc σ τ)).2
  · intro y r tr tr'
    obtain ⟨c,rfl,hc⟩ := lift y tr
    obtain ⟨d,rfl,hd⟩ := lift r tr'
    obtain ⟨τ,eq⟩ := laws.unique _ _ _ _ hc hd
    exact ⟨τ,funext fun i => congrArg j (congrFun eq i)⟩
  · rintro t ⟨nw,ht,edge⟩
    obtain ⟨u,rfl⟩ := piece.threshold (finiteOrder o k) (by omega) (by omega) ht
    obtain ⟨c,hc⟩ := laws.total w b u
      ⟨(node_iff k j n w).mpr ⟨nk,nw⟩,(threshold_iff k j 1 u).mpr ⟨by omega,ht⟩,
        (edge_iff nk.le j b u).mpr edge⟩
    exact ⟨j ∘ c,((transfer_iff k j n w b c).mp hc).2⟩

omit [lang.Structure M] in
private theorem side_input
    (source : FromSide f (transferSymbol n) (transferPack n z a y)) :
    CommonInput f z a ∧ Set.range y ⊆ Set.range f := by
  obtain ⟨w,b,c,rfl,rfl,rfl,_⟩ := FromSide.tr source
  exact ⟨⟨Set.mem_range_self _,Set.range_comp_subset_range b f⟩,
    Set.range_comp_subset_range c f⟩

omit [lang.Structure A] [lang.Structure M] in
/-- New order parameters need not be in the root. Every old non-order
position of the request does lie there. -/
private theorem in_root (ran : Set.range f = {x | x ≠ g (.inr ())})
    (legal : q.Legal MapBlockLaws) {w : (U ⊕ X) ⊕ Unit} (old : g w ∈ Set.range f)
    (nonorder : letI := q.full.model; ¬ InOrder w) : w ∈ Set.range q.rootInclusion := by
  rcases w with (i | x) | ⟨⟩
  · exact (nonorder (legal.ordered.2.1 i)).elim
  · exact ⟨.inr x,rfl⟩
  · rw [ran] at old
    exact (old rfl).elim

omit [NeZero n] in
private theorem right_level (legal : q.Legal MapBlockLaws) (right : q.full.Matches g)
    (o : OrderLaws M) (nz : Node n z) (mem : z ∈ Set.range g) : n < q.height := by
  obtain ⟨w,rfl⟩ := mem
  let _ := q.full.model
  have sort := right.inSort ((legal.sort_iff (q.sortAt w) w).mpr rfl)
  have eq : SortTag.nodes n = q.sortAt w := by
    by_contra ne
    exact o.disjoint _ _ ne _ nz sort
  exact Diagram.node_bound legal.symbols ((legal.sort_iff _ w).mpr eq)

omit [lang.Structure A] in
/-- At a shared input a transfer from the request has an old output.
Only the request needs a bound on the transfer symbol here. -/
private theorem right_output (ran : Set.range f = {x | x ≠ g (.inr ())})
    (legal : q.Legal MapBlockLaws) (right : q.full.Matches g) (inside : CommonInput f z a)
    (source : letI := q.full.model; FromSide g (transferSymbol n) (transferPack n z a y)) :
    Set.range y ⊆ Set.range f := by
  let _ := q.full.model
  have nk : n < q.height := by
    obtain ⟨_,_,raw⟩ := source
    exact (transferSymbol_mem_iff _ _).mp (Diagram.symbol_mem legal.symbols raw)
  obtain ⟨w,b,c,rfl,rfl,rfl,tc⟩ := FromSide.tr source
  obtain ⟨_,nw,_,hb,_⟩ := (legal.full.maps n nk).typed _ _ _ tc
  obtain ⟨v,rfl⟩ := in_root ran legal inside.1
    (legal.full.order.disjoint (.nodes n) .order (by simp) _ nw)
  have sub : Set.range b ⊆ Set.range q.rootInclusion := by
    rintro _ ⟨i,rfl⟩
    exact in_root ran legal (inside.2 (Set.mem_range_self i))
      (legal.full.order.disjoint (.vertices (n-1)) .order (by simp) _ (hb.2.1 i))
  obtain ⟨a,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp sub
  let _ := q.root.model
  obtain ⟨d,_,rfl⟩ := (legal.transfer_iff v a c).mp tc
  rw [ran]
  rintro _ ⟨i,rfl⟩
  exact right.1.ne (show q.rootInclusion (d i) ≠ .inr () by simp [ExtensionRequest.rootInclusion])

/-- Prefer the old piece for a shared input. In the remaining case a
request containing the input could be too short only for an inactive selector. -/
private theorem check_input (p : Construction.Piece (n+1) f)
    (ran : Set.range f = {x | x ≠ g (.inr ())})
    (legal : q.Legal MapBlockLaws) (right : q.full.Matches g)
    (rows : RowsFromPieces f q g) (o : OrderLaws M)
    (tr : TransferRule f q g o) (z : M) (a : Fin (width n) → M) :
    AtInput n z a := by
  by_cases l : CommonInput f z a
  · apply in_piece p o (Nat.lt_succ_self n) l
    intro y hy
    rcases (tr n z a y).mp hy with src | src | mix
    · exact (side_input src).2
    · exact right_output ran legal right l src
    · exact (mix.2.1 l).elim
  let _ := q.full.model
  have req := piece_of_match legal.full (request_match legal right)
  by_cases r : n < q.height ∧ CommonInput g z a
  · apply in_piece req o r.1 r.2
    intro y hy
    rcases (tr n z a y).mp hy with src | src | mix
    · exact (l (side_input src).1).elim
    · exact (side_input src).2
    · exact (mix.2.2.1 r.2).elim
  have only {y : Fin (width (n+1)) → M} (hy : transfer n z a y) :
      Active n z a (o.value 1) ∧ ¬ CommonInput g z a ∧ y = fun _ => z := by
    rcases (tr n z a y).mp hy with src | src | ⟨act,_,ng,eq⟩
    · exact (l (side_input src).1).elim
    · have inside := (side_input src).1
      obtain ⟨_,_,raw⟩ := src
      exact (r ⟨(transferSymbol_mem_iff _ _).mp (Diagram.symbol_mem legal.symbols raw),inside⟩).elim
    · exact ⟨act,ng,eq⟩
  have diag (ed : EdgeAt n a (o.value 1)) :
      Listed n a (o.value 1) ∧ ∀ σ : Equiv.Perm (Fin (width n)), EdgeAt n (a ∘ σ) (o.value 1) := by
    rcases rows n (fun _ => a) _ _ ed with src | src
    · exact diagonal_piece p (Nat.le_succ _) (o.threshold_value 1) ed src
    · have nk : n ≤ q.height := by
        obtain ⟨_,_,raw⟩ := src
        exact (tableSymbol_mem_iff _ _).mp (Diagram.symbol_mem legal.symbols raw)
      exact diagonal_piece req nk (o.threshold_value 1) ed src
  constructor
  · intro y hy
    obtain ⟨⟨nz,ht,edge⟩,_,eq⟩ := only hy
    exact ⟨_,nz,ht,(diag edge).1,.inl eq⟩
  · intro y hy σ τ
    obtain ⟨⟨nz,ht,edge⟩,ng,rfl⟩ := only hy
    have lf : ¬ CommonInput f z (a ∘ σ) := by
      rwa [CommonInput,σ.surjective.range_comp]
    have rg : ¬ CommonInput g z (a ∘ σ) := by
      rwa [CommonInput,σ.surjective.range_comp]
    exact (tr n _ _ _).mpr (.inr (.inr ⟨⟨nz,ht,(diag edge).2 σ⟩,lf,rg,rfl⟩))
  · intro y v hy hv
    obtain ⟨_,_,rfl⟩ := only hy
    obtain ⟨_,_,rfl⟩ := only hv
    exact ⟨Equiv.refl _,rfl⟩
  · intro t act
    have eq : t = o.value 1 := (o.threshold_iff 1 t).mp act.2.1
    subst t
    have ng : ¬ CommonInput g z a := fun h => r ⟨right_level legal right o act.1 h.1,h⟩
    exact ⟨fun _ => z,(tr n _ _ _).mpr (.inr (.inr ⟨act,l,ng,rfl⟩))⟩

end StepMaps

/-- The paste satisfies all four map laws at every positive level.
At level m only the old diagram through m+1 is used. -/
theorem maps (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (left : ∀ h, (diagram h (id : A → A)).Matches f)
    (ran : Set.range f = {x | x ≠ g (.inr ())})
    (legal : q.Legal MapBlockLaws) (right : q.full.Matches g)
    (rows : RowsFromPieces f q g) (o : OrderLaws M) (tr : TransferRule f q g o) :
    ∀ m [NeZero m], MapLaws m M := by
  intro m nz
  have p := piece_of_match (old (m+1)) (left (m+1))
  have step := StepMaps.check_input (n := m) p ran legal right rows o tr
  exact ⟨fun z a => (step z a).typed,fun z a => (step z a).perm,
    fun z a => (step z a).unique,fun z a => (step z a).total⟩

end VCSimpler.FO.Auxiliary.FaceWeight
