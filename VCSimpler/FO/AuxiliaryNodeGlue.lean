module

public import VCSimpler.FO.AuxiliaryNodeGlueLinks

/-! # Completing the similarity relation of a finite span

On a mixed pair take the greatest old order value at which the nodes
are linked, with the zero threshold always available. Equivalently,
this is the greatest of the minima along common nodes, with default
zero. The construction uses only the two input diagrams.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {A B M : Type} [lang.Structure A] [lang.Structure B] {h k i : ℕ}
  {f : A → M} {g : B → M} {top : M} {x y z u v w t p q : M}

namespace NodeGlue

def Value (f : A → M) (u : M) : Prop := ∃ a, u = f a ∧ InOrder a

def Candidate (f : A → M) (g : B → M) (top : M) (i : ℕ) (x y u : M) : Prop :=
  Value f u ∧ ((∃ a, u = f a ∧ Threshold 0 a) ∨ Link f g top i u x y)

def Best (f : A → M) (g : B → M) (top : M) (i : ℕ) (x y u : M) : Prop :=
  Candidate f g top i x y u ∧ ∀ v, Candidate f g top i x y v → ¬ Less f top u v

/-- Mixed tuples are specified without a structure on M. -/
structure Mixed (k : ℕ) (f : A → M) (g : B → M) (top : M)
    (i : ℕ) (x y u : M) : Prop where
  level : i < k
  separate : ¬ Together f g x y
  left : EitherOne f g (SortTag.nodes i).symbol x
  right : EitherOne f g (SortTag.nodes i).symbol y
  ne : x ≠ y
  best : Best f g top i x y u

theorem candidate_symm (L : Span h k f g top) (a : Candidate f g top i x y u) :
    Candidate f g top i y x u :=
  ⟨a.1,a.2.imp_right (link_symm L)⟩

theorem mixed_symm (L : Span h k f g top) (a : Mixed k f g top i x y u) :
    Mixed k f g top i y x u :=
  ⟨a.level,fun b => a.separate (together_symm b),a.right,a.left,a.ne.symm,
    candidate_symm L a.best.1,fun v hv => a.best.2 v (candidate_symm L hv)⟩

variable [lang.Structure M]

omit [lang.Structure A] [lang.Structure B] in
private theorem maximum (o : FiniteOrderLaws h M) {U : Set M} (fin : U.Finite)
    (ne : U.Nonempty) : ∃ u ∈ U, ∀ v ∈ U, ¬ Below u v := by
  induction U, fin using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty ne).elim
  | @insert a U _ _ ih =>
    rcases U.eq_empty_or_nonempty with rfl | un
    · refine ⟨a,.inl rfl,?_⟩
      rintro v (rfl|hv)
      · exact o.irrefl _
      · exact False.elim hv
    obtain ⟨u,hu,m⟩ := ih un
    by_cases lt : Below u a
    · refine ⟨a,.inl rfl,?_⟩
      rintro v (rfl|hv)
      · exact o.irrefl _
      · exact fun e => m _ hv (o.trans _ _ _ lt e)
    · refine ⟨u,.inr hu,?_⟩
      rintro v (rfl|hv)
      · exact lt
      · exact m _ hv

variable (P : NodeData h k f g top (Mixed k f g top))
include P

theorem value_order (a : Value f u) : InOrder u := by
  obtain ⟨b,rfl,hb⟩ := a
  exact (ordL P _).mpr hb

theorem zero_candidate (ht : Threshold 0 t) : Candidate f g top i x y t := by
  obtain ⟨a,rfl,ha⟩ := (P.th _ _).mp ht
  exact ⟨⟨a,rfl,P.left.laws.order.threshold_mem _ _ ha⟩,.inl ⟨a,rfl,ha⟩⟩

theorem best_exists [Finite M] (i : ℕ) (x y : M) : ∃! u, Best f g top i x y u := by
  obtain ⟨t,ht,_⟩ := P.order.singleton 0 (Nat.zero_le _)
  let U := {u | Candidate f g top i x y u}
  obtain ⟨u,hu,hi⟩ := maximum P.order (Set.toFinite U) ⟨t,zero_candidate P ht⟩
  refine ⟨u,⟨hu,fun v hv e => hi v hv ((less P _ _).mp e)⟩,?_⟩
  intro v hv
  rcases P.order.linear v u (value_order P hv.1.1) (value_order P hu.1) with e|lt|lt
  · exact e
  · exact (hv.2 _ hu ((less P _ _).mpr lt)).elim
  · exact (hi v hv.1 lt).elim

theorem typed (a : Similarity i x y u) :
    Node i x ∧ Node i y ∧ x ≠ y ∧ Value f u := by
  rcases (P.sim _ _ _ _).mp a with r|⟨_,m⟩
  · exact old_typed P r
  · exact ⟨(P.nd _ _).mpr m.left,(P.nd _ _).mpr m.right,m.ne,m.best.1.1⟩

theorem similarity [Finite M] (hx : Node i x) (hy : Node i y) (ne : x ≠ y) :
    ∃! u, Similarity i x y u := by
  by_cases side : Together f g x y
  · obtain ⟨u,r,uniq⟩ := old_exists P hx hy ne side
    refine ⟨u,(P.sim _ _ _ _).mpr (.inl r),?_⟩
    intro v hv
    exact uniq _ (((P.sim _ _ _ _).mp hv).resolve_right fun a => a.1 side)
  · have ik : i < k := by
      rcases place P hx with left|right
      · rcases place P hy with a|b
        · exact (side (.inl ⟨left,a⟩)).elim
        · exact b.1
      · exact right.1
    obtain ⟨u,m,uniq⟩ := best_exists P i x y
    refine ⟨u,(P.sim _ _ _ _).mpr (.inr ⟨side,ik,side,(P.nd _ _).mp hx,
      (P.nd _ _).mp hy,ne,m⟩),?_⟩
    intro v hv
    rcases (P.sim _ _ _ _).mp hv with a|⟨_,b⟩
    · exact (side (together a)).elim
    · exact uniq _ b.best

theorem symm (L : Span h k f g top) (a : Similarity i x y u) : Similarity i y x u := by
  rw [P.sim] at a ⊢
  rcases a with a|⟨_,m⟩
  · exact .inl (old_symm L a)
  · exact .inr ⟨(mixed_symm L m).separate,mixed_symm L m⟩

theorem floor (a : Similarity i x y u) (ht : Threshold 0 t) : ¬ Below u t := by
  rcases (P.sim _ _ _ _).mp a with a|⟨_,m⟩
  · exact old_floor P a ht
  · exact fun lt => m.best.2 _ (zero_candidate P ht) ((less P _ _).mpr lt)

/-- A positive similarity is attained by a link at its own value. -/
theorem attained (a : Similarity i x y u) (nz : ¬ Threshold 0 u) :
    Link f g top i u x y := by
  rcases (P.sim _ _ _ _).mp a with r|⟨_,m⟩
  · exact .inl (.inr ⟨u,r,fun e => P.order.irrefl u ((less P _ _).mp e)⟩)
  · exact m.best.1.2.resolve_left fun e => nz ((P.th _ _).mpr e)

/-- A link supplies a lower bound also on pairs in one piece, by
contraction and uniqueness of their inherited similarity. -/
theorem lower_bound (a : Similarity i x y u) (ht : Value f t)
    (b : Link f g top i t x y) : ¬ Below u t := by
  rcases (P.sim _ _ _ _).mp a with r|⟨_,m⟩
  · obtain ⟨hx,hy,ne,_⟩ := old_typed P r
    rcases collapse P b (together r) with e|⟨v,hv,nv⟩
    · exact (ne e).elim
    obtain rfl := (old_exists P hx hy ne (together r)).unique r hv
    exact fun e => nv ((less P _ _).mpr e)
  · exact fun e => m.best.2 _ ⟨ht,.inr b⟩ ((less P _ _).mpr e)

theorem ultrametric (a : Similarity i x y u) (b : Similarity i y z v)
    (c : Similarity i x z w) : ¬ (Below w u ∧ Below w v) := by
  rintro ⟨wu,wv⟩
  have hu := (typed P a).2.2.2
  have hv := (typed P b).2.2.2
  have l := attained P a (fun e => floor P c e wu)
  have r := attained P b (fun e => floor P c e wv)
  rcases P.order.linear u v (value_order P hu) (value_order P hv) with rfl|lt|lt
  · exact lower_bound P c hu (link_trans P l r) wu
  · exact lower_bound P c hu (link_trans P l (link_down P r lt)) wu
  · exact lower_bound P c hv (link_trans P (link_down P l lt) r) wv

theorem monotone (xp : Parent i x p) (yq : Parent i y q)
    (a : Similarity (i+1) x y u) (b : Similarity i p q v) : ¬ Below v u := by
  intro lt
  have path := attained P a (fun e => floor P b e lt)
  exact lower_bound P b (typed P a).2.2.2 (link_parent P path xp yq) lt

/-- Exact maximum-of-minima rule. The assigned value dominates zero and
every two-step minimum, and is either zero or a minimum attained through
a node of the intersection. -/
theorem greatest_min (a : Similarity i x y u) (sep : ¬ Together f g x y) :
    (∀ t, Threshold 0 t → ¬ Below u t) ∧
    (∀ z v w, Similarity i x z v → Similarity i z y w → ¬ (Below u v ∧ Below u w)) ∧
    (Threshold 0 u ∨ ∃ z v w, z ∈ Set.range f ∧ z ∈ Set.range g ∧
      Old f g i x z v ∧ Old f g i z y w ∧ ¬ Below v u ∧ ¬ Below w u ∧ (u = v ∨ u = w)) := by
  refine ⟨fun _ => floor P a,fun _ _ _ b c => ultrametric P b c a,?_⟩
  by_cases zero : Threshold 0 u
  · exact .inl zero
  have direct : ¬ High f g top i u x y := by
    rintro (eq|⟨_,r,_⟩)
    · exact (typed P a).2.2.1 eq
    · exact sep (together r)
  obtain ⟨z,l,r,b,c⟩ := (attained P a zero).resolve_left direct
  rcases b with rfl|⟨v,b,hv⟩
  · exact (direct c).elim
  rcases c with rfl|⟨w,c,hw⟩
  · exact (direct (.inr ⟨_,b,hv⟩)).elim
  rw [less P] at hv hw
  refine .inr ⟨z,v,w,l,r,b,c,hv,hw,?_⟩
  have ord := value_order P (typed P a).2.2.2
  rcases P.order.linear u v ord (old_order P b) with eq|lt|lt
  · exact .inl eq
  · rcases P.order.linear u w ord (old_order P c) with eq|gt|gt
    · exact .inr eq
    · exact (ultrametric P ((P.sim _ _ _ _).mpr (.inl b))
        ((P.sim _ _ _ _).mpr (.inl c)) a ⟨lt,gt⟩).elim
    · exact (hw gt).elim
  · exact (hv lt).elim

end NodeGlue

/-- The maximal common-node prescription completes all of S1 for the
unmarked nodes of the union, independently of the other relations. -/
theorem Span.nodeCompletion [Finite A] [Finite B] [Finite M] (P : Span h k f g top) :
    NodeCompletion h k f g top := by
  refine ⟨NodeGlue.Mixed k f g top,fun _ _ _ _ a => a.level,?_⟩
  intro _ d
  refine ⟨fun _ _ _ => NodeGlue.parent_typed d,fun _ _ => NodeGlue.parent d,?_,
    fun _ _ _ => NodeGlue.similarity d,fun _ _ _ _ => NodeGlue.symm d P,
    fun _ _ _ _ _ => NodeGlue.floor d,fun _ _ _ _ _ _ _ => NodeGlue.ultrametric d,
    fun _ _ _ _ _ _ _ => NodeGlue.monotone d⟩
  intro i x y u r
  obtain ⟨a,b,c,e⟩ := NodeGlue.typed d r
  exact ⟨a,b,c,NodeGlue.value_order d e⟩

end VCSimpler.FO.Auxiliary.Construction
