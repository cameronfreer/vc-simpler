module

public import VCSimpler.FO.AuxiliaryPasteOrder

/-! # Transport in the pasted finite diagram

For a selector and input edge contained in one piece, closure on the
intersection keeps every possible output in that piece. If neither piece
contains both the selector and its input, the only output repeats the
selector. The diagonal edge test still comes from one piece, possibly at
its top level where there is no outgoing map law.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction.Paste.Read

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction MapClause
open UnsignedCode.ForRule (pack tableSymbol)

variable {A B M : Type} [lang.Structure A] [lang.Structure B] [lang.Structure M]
  {h k n : ℕ} {f : A → M} {g : B → M} {top : M} {s : ℕ → M → M → M → Prop}

/-- S3 on the support of a single edge allows every listing, including
at a level with no map into the next level. -/
private theorem diagonal [NeZero n] (L : FiniteLaws k A MapBlockLaws) (nk : n ≤ k)
    {t : A} {a : Fin (width n) → A} (ht : Threshold 1 t) (edge : EdgeAt n a t) :
    Listed n a t ∧ ∀ σ : Equiv.Perm (Fin (width n)), EdgeAt n (a ∘ σ) t := by
  classical
  have th (i : Fin (n+1)) : ∃ u : A, Threshold i.val u :=
    (L.order.singleton i.val ((Nat.le_of_lt_succ i.isLt).trans nk)).exists
  choose u hu using th
  have one : u (first n) = t :=
    (L.order.singleton 1 ((NeZero.pos n).trans_le nk)).unique (hu (first n)) ht
  have row : Row n (fun _ => a) (u (first n)) (u (first n)) := by
    rw [one]
    exact edge
  have ty := L.typing n (fun _ => a) _ _ row
  have inj : Function.Injective a :=
    (L.tables.edges hu ty.vertex (ty.light _ (hu 0)) (i := first n) (j := first n) row 0).1
  refine ⟨⟨edge,ty.vertex 0,inj⟩,fun σ => ?_⟩
  have light : Light (n-1) a (u 0) :=
    ⟨ty.vertex 0,fun i j ne => ty.light _ (hu 0) 0 i 0 j (inj.ne ne)⟩
  have bound : width n ≤ (n+1) * width n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨_,_,_,_,_,_,_,_,_,read⟩ := L.tables n _ bound a u hu light
  obtain ⟨b,hb,values⟩ := (read (fun _ => id) (first n) (first n)).mp row
  rw [← one]
  refine (read (fun _ => σ) (first n) (first n)).mpr ⟨b,fun i => ?_,values⟩
  rw [← hb i, Finset.image_univ_equiv, Finset.image_id]

/-- Pull the diagonal back to the piece supplying its row. -/
private theorem diagonalSide [NeZero n] (L : Good k A) (piece : Piece k f)
    {a : Fin (width n) → M} {t : M} (ht : Threshold 1 t) (edge : EdgeAt n a t)
    (source : FromSide f (tableSymbol .factorial n) (pack .factorial (n := n) (fun _ => a) t t)) :
    Listed n a t ∧ ∀ σ : Equiv.Perm (Fin (width n)), EdgeAt n (a ∘ σ) t := by
  obtain ⟨b,u,_,eq,rfl,_,row⟩ := FromSide.row source
  have nk := (tableSymbol_mem_iff k n).mp (L.supported _ _ row)
  have ea : a = f ∘ b 0 := congrFun eq 0
  subst a
  let _ := (diagram k f).model
  have th : Threshold 1 u := (threshold_iff k f _ _).mpr ⟨(NeZero.pos n).trans_le nk,ht⟩
  obtain ⟨ha,perm⟩ := diagonal piece.finite nk th ((edge_iff nk f (b 0) u).mpr edge)
  exact ⟨(listed_iff nk piece.inj _ _).mp ha,
    fun σ => (edge_iff nk f (b 0 ∘ σ) u).mp (perm σ)⟩

variable (P : Read h k f g top s)

include P in
private theorem diagonalPaste [NeZero n] {a : Fin (width n) → M} {t : M}
    (ht : Threshold 1 t) (edge : EdgeAt n a t) :
    Listed n a t ∧ ∀ σ : Equiv.Perm (Fin (width n)), EdgeAt n (a ∘ σ) t := by
  rcases (P.row (n := n) (fun _ => a) t t).mp edge with l | r
  · exact diagonalSide P.left P.leftPiece ht edge l
  · exact diagonalSide P.right P.rightPiece ht edge r

/-- The four map obligations with a fixed selector and input list. -/
private structure AtInput (n : ℕ) [NeZero n] (z : M) (a : Fin (width n) → M) : Prop where
  typed : ∀ y, transfer n z a y → ∃ t, Typed n z a y t
  perm : ∀ y, transfer n z a y →
    ∀ (σ : Equiv.Perm (Fin (width n))) (τ : Equiv.Perm (Fin (width (n+1)))),
      transfer n z (a ∘ σ) (y ∘ τ)
  unique : ∀ y r, transfer n z a y → transfer n z a r →
    ∃ τ : Equiv.Perm (Fin (width (n+1))), r = y ∘ τ
  total : ∀ t, Active n z a t → ∃ y, transfer n z a y

/-- Once all outputs over this input stay in the piece, use its induced
diagram for all four obligations, with the same input and output positions. -/
private theorem inputSide {D : Type} {j : D → M} [NeZero n] (piece : Piece k j)
    (ord : FiniteOrderLaws h M) (nk : n < k) (nh : n < h) {z : M} {a : Fin (width n) → M}
    (inside : CommonInput j z a)
    (outputs : ∀ y, transfer n z a y → Set.range y ⊆ Set.range j) : AtInput n z a := by
  obtain ⟨⟨w,rfl⟩,sub⟩ := inside
  obtain ⟨b,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp sub
  let _ := (diagram k j).model
  have maps := piece.finite.maps n nk
  have lift (y) (tr : transfer n (j w) (j ∘ b) y) :
      ∃ c, y = j ∘ c ∧ transfer n w b c := by
    obtain ⟨c,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp (outputs y tr)
    exact ⟨c,rfl,(transfer_iff k j n w b c).mpr ⟨nk,tr⟩⟩
  constructor
  · intro y tr
    obtain ⟨c,rfl,hc⟩ := lift y tr
    obtain ⟨t,nw,ht,hb,out⟩ := maps.typed _ _ _ hc
    refine ⟨j t,((node_iff k j _ _).mp nw).2,((threshold_iff k j _ _).mp ht).2,
      (listed_iff nk.le piece.inj b t).mp hb,?_⟩
    rcases out with eq | listed
    · exact .inl (funext fun i => congrArg j (congrFun eq i))
    · exact .inr ((listed_iff (Nat.succ_le_of_lt nk) piece.inj _ _).mp listed)
  · intro y tr σ τ
    obtain ⟨c,rfl,hc⟩ := lift y tr
    exact ((transfer_iff k j n w (b ∘ σ) (c ∘ τ)).mp (maps.perm _ _ _ hc σ τ)).2
  · intro y r tr tr'
    obtain ⟨c,rfl,hc⟩ := lift y tr
    obtain ⟨d,rfl,hd⟩ := lift r tr'
    obtain ⟨τ,eq⟩ := maps.unique _ _ _ _ hc hd
    exact ⟨τ,funext fun i => congrArg j (congrFun eq i)⟩
  · rintro t ⟨nw,ht,edge⟩
    obtain ⟨u,rfl⟩ := piece.threshold ord (by omega) (by omega) ht
    obtain ⟨c,hc⟩ := maps.total w b u
      ⟨(node_iff k j n w).mpr ⟨nk,nw⟩,(threshold_iff k j 1 u).mpr ⟨by omega,ht⟩,
        (edge_iff nk.le j b u).mpr edge⟩
    exact ⟨j ∘ c,((transfer_iff k j n w b c).mp hc).2⟩

omit [lang.Structure M] in
private theorem sideInput [NeZero n] {z : M} {a y}
    (source : FromSide f (transferSymbol n) (transferPack n z a y)) :
    CommonInput f z a ∧ Set.range y ⊆ Set.range f := by
  obtain ⟨w,b,c,rfl,rfl,rfl,_⟩ := FromSide.tr source
  exact ⟨⟨Set.mem_range_self _,Set.range_comp_subset_range b f⟩,
    Set.range_comp_subset_range c f⟩

omit [lang.Structure M] in
private theorem sideLevel [NeZero n] {z : M} {a y} (L : Good k B)
    (source : FromSide g (transferSymbol n) (transferPack n z a y)) : n < k := by
  obtain ⟨_,_,rel⟩ := source
  exact (transferSymbol_mem_iff k n).mp (L.supported _ _ rel)

include P

/-- A node in the right range has a right-hand level, even when its
node predicate was read on the left. -/
private theorem rightLevel {z : M} (nz : Node n z) (right : z ∈ Set.range g) : n < k := by
  obtain ⟨b,rfl⟩ := right
  rcases P.right.retained b with hb | ⟨i,hi,hb⟩ | ⟨i,_,hb⟩
  · have ord := P.ofRight SortTag.order.symbol ![b] hb
    rw [show g ∘ ![b] = ![g b] by funext j; fin_cases j; rfl] at ord
    exact (P.apart (.nodes n) .order (by simp) _ nz ord).elim
  · have ne : n = i := by
      by_contra e
      exact P.apart (.nodes n) (.nodes i) (by simpa using e) _ nz
        ((P.nd _ _).mpr (.inr ⟨b,rfl,hb⟩))
    exact ne.symm ▸ hi
  · exact (P.apart (.nodes n) (.vertices i) (by simp) _ nz
      ((P.vert _ _).mpr (.inr ⟨b,rfl,hb⟩))).elim

/-- We use the left piece whenever possible. A transfer supplied by the
right piece on such an input has its whole output in the intersection. -/
private theorem outputsLeft [NeZero n] {z : M} {a : Fin (width n) → M}
    (left : CommonInput f z a) (y) (tr : transfer n z a y) : Set.range y ⊆ Set.range f := by
  rcases (P.tr z a y).mp tr with src | src | ⟨mixed,_⟩
  · exact (sideInput src).2
  · have nk := sideLevel P.right src
    obtain ⟨w,b,c,rfl,rfl,rfl,tc⟩ := FromSide.tr src
    have sub : Set.range b ⊆ g ⁻¹' Set.range f := by
      rintro _ ⟨j,rfl⟩
      exact left.2 (Set.mem_range_self j)
    have out := P.closedR.transfer n nk w left.1 b sub c tc
    rintro _ ⟨j,rfl⟩
    exact out (Set.mem_range_self j)
  · exact (mixed.2.2.1 left).elim

private theorem outputsRight [NeZero n] {z : M} {a : Fin (width n) → M}
    (left : ¬ CommonInput f z a) (right : CommonInput g z a)
    (y) (tr : transfer n z a y) : Set.range y ⊆ Set.range g := by
  rcases (P.tr z a y).mp tr with src | src | ⟨mixed,_⟩
  · exact (left (sideInput src).1).elim
  · exact (sideInput src).2
  · exact (mixed.2.2.2 right).elim

/-- Outside the two pieces the only allowed transfer is undefined,
and its input must pass the ordinary diagonal test. -/
private theorem mixed_iff [NeZero n] {z : M} {a : Fin (width n) → M}
    (left : ¬ CommonInput f z a) (right : ¬ (n < k ∧ CommonInput g z a)) (y) :
    transfer n z a y ↔ (∃ t, Active n z a t) ∧ y = fun _ => z := by
  rw [P.tr]
  constructor
  · rintro (src | src | ⟨⟨nz,⟨t,ht,row⟩,_,_⟩,eq⟩)
    · exact (left (sideInput src).1).elim
    · exact (right ⟨sideLevel P.right src,(sideInput src).1⟩).elim
    · exact ⟨⟨t,(P.nd _ _).mpr nz,(P.threshold _ _).mpr ht,
        (P.row (n := n) (fun _ => a) _ _).mpr row⟩,eq⟩
  · rintro ⟨⟨t,nz,ht,edge⟩,eq⟩
    exact .inr (.inr ⟨⟨(P.nd _ _).mp nz,⟨t,(P.threshold _ _).mp ht,
      (P.row (n := n) (fun _ => a) _ _).mp edge⟩,left,
      fun rg => right ⟨P.rightLevel nz rg.1,rg⟩⟩,eq⟩)

private theorem inputMixed [NeZero n] {z : M} {a : Fin (width n) → M}
    (left : ¬ CommonInput f z a) (right : ¬ (n < k ∧ CommonInput g z a)) :
    AtInput n z a := by
  constructor
  · intro y tr
    obtain ⟨⟨t,nz,ht,edge⟩,eq⟩ := (P.mixed_iff left right y).mp tr
    exact ⟨t,nz,ht,(P.diagonalPaste ht edge).1,.inl eq⟩
  · intro y tr σ τ
    obtain ⟨⟨t,nz,ht,edge⟩,rfl⟩ := (P.mixed_iff left right y).mp tr
    have l : ¬ CommonInput f z (a ∘ σ) := by
      rwa [CommonInput,σ.surjective.range_comp]
    have r : ¬ (n < k ∧ CommonInput g z (a ∘ σ)) := by
      rwa [CommonInput,σ.surjective.range_comp]
    exact (P.mixed_iff l r _).mpr ⟨⟨t,nz,ht,(P.diagonalPaste ht edge).2 σ⟩,rfl⟩
  · intro y v tr tr'
    obtain ⟨_,rfl⟩ := (P.mixed_iff left right y).mp tr
    obtain ⟨_,rfl⟩ := (P.mixed_iff left right v).mp tr'
    exact ⟨Equiv.refl _,rfl⟩
  · intro t act
    exact ⟨_,(P.mixed_iff left right _).mpr ⟨⟨t,act⟩,rfl⟩⟩

private theorem checkInput [NeZero n] (nh : n < h) (z : M) (a : Fin (width n) → M) :
    AtInput n z a := by
  by_cases l : CommonInput f z a
  · exact inputSide P.leftPiece P.order nh nh l (P.outputsLeft l)
  by_cases r : n < k ∧ CommonInput g z a
  · exact inputSide P.rightPiece P.order r.1 nh r.2 (P.outputsRight l r.2)
  exact P.inputMixed l r

/-- The pasted selector relation is typed, invariant under both
permutations, single-valued up to output listing, and total on active inputs. -/
theorem maps (n : ℕ) [NeZero n] (nh : n < h) : MapLaws n M where
  typed z a := (P.checkInput nh z a).typed
  perm z a := (P.checkInput nh z a).perm
  unique z a := (P.checkInput nh z a).unique
  total z a := (P.checkInput nh z a).total

/-- A defined transfer comes from a piece containing the selector and
the entire input edge, at a height where its map law is available. -/
theorem transfers : ∀ n [NeZero n], n < h → ∀ z a y, DefinedTransfer n z a y →
    (z ∈ Set.range f ∧ Set.range a ⊆ Set.range f) ∨
      (n < k ∧ z ∈ Set.range g ∧ Set.range a ⊆ Set.range g) := by
  intro n nz nh z a y tr
  rcases (P.tr z a y).mp tr.1 with src | src | ⟨_,eq⟩
  · exact .inl (sideInput src).1
  · exact .inr ⟨sideLevel P.right src,(sideInput src).1⟩
  · exact (tr.2 eq).elim

end VCSimpler.FO.Auxiliary.Construction.Paste.Read
