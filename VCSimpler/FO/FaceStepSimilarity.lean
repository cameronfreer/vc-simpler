module

public import VCSimpler.FO.FaceStepSimilarityBest

/-! # The node laws after pasting a finite diagram into an arbitrary old carrier -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction Restriction

variable {A B M : Type} [lang.Structure A] [lang.Structure B] {k i : ℕ}
  {f : A → M} {g : B → M} {x y z u v w t p q : M}

namespace SimGlue

open Construction.NodeGlue (together together_symm)

variable [lang.Structure M] (P : Setup k f g)
include P

theorem typed (a : Similarity i x y u) :
    Node i x ∧ Node i y ∧ x ≠ y ∧ Value f u := by
  rcases (P.sim _ _ _ _).mp a with r|⟨_,m⟩
  · exact old_typed P r
  · exact ⟨(P.nd _ _).mpr m.left,(P.nd _ _).mpr m.right,m.ne,m.best.1.1⟩

theorem similarity [Finite B] (hx : Node i x) (hy : Node i y) (ne : x ≠ y) :
    ∃! u, Similarity i x y u := by
  by_cases side : Together f g x y
  · obtain ⟨u,r,uniq⟩ := old_exists P hx hy ne side
    refine ⟨u,(P.sim _ _ _ _).mpr (.inl r),?_⟩
    intro v hv
    exact uniq _ (((P.sim _ _ _ _).mp hv).resolve_right fun a => a.1 side)
  · obtain ⟨u,m,uniq⟩ := best_exists P i ne side
    refine ⟨u,(P.sim _ _ _ _).mpr (.inr ⟨side,side,(P.nd _ _).mp hx,
      (P.nd _ _).mp hy,ne,m⟩),?_⟩
    intro v hv
    rcases (P.sim _ _ _ _).mp hv with a|⟨_,b⟩
    · exact (side (together a)).elim
    · exact uniq _ b.best

theorem symm (a : Similarity i x y u) : Similarity i y x u := by
  rw [P.sim] at a ⊢
  rcases a with a|⟨_,m⟩
  · exact .inl (old_symm P a)
  · exact .inr ⟨(mixed_symm P m).separate,mixed_symm P m⟩

theorem floor (a : Similarity i x y u) (ht : Threshold 0 t) : ¬ Below u t := by
  rcases (P.sim _ _ _ _).mp a with a|⟨_,m⟩
  · exact old_floor P a ht
  · exact fun lt => m.best.2 _ (zero_candidate P ht) ((less P _ _).mpr lt)

/-- A positive similarity is attained by a link at its own value. -/
theorem attained (a : Similarity i x y u) (nz : ¬ Threshold 0 u) :
    Link f g i u x y := by
  rcases (P.sim _ _ _ _).mp a with r|⟨_,m⟩
  · exact .inl (.inr ⟨u,r,fun e => P.order.irrefl u ((less P _ _).mp e)⟩)
  · exact m.best.1.2.resolve_left fun e => nz ((P.th _ _).mpr e)

/-- A link supplies a lower bound also on pairs in one piece, by
contraction and uniqueness of their inherited similarity. -/
theorem lower_bound (a : Similarity i x y u) (ht : Value f t)
    (b : Link f g i t x y) : ¬ Below u t := by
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
  obtain ⟨z,v,w,l,r,b,c,hv,hw⟩ :=
    anchor P (typed P a).2.2.1 sep (attained P a zero)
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

/-- The full node laws, using just the old node laws on the left. -/
theorem Setup.nodes [Finite B] : NodeLaws M := by
  refine ⟨fun _ _ _ => parent_typed P,fun _ _ => parent P,?_,
    fun _ _ _ => similarity P,fun _ _ _ _ => symm P,
    fun _ _ _ _ _ => floor P,fun _ _ _ _ _ _ _ => ultrametric P,
    fun _ _ _ _ _ _ _ => monotone P⟩
  intro i x y u r
  obtain ⟨a,b,c,e⟩ := typed P r
  exact ⟨a,b,c,value_order P e⟩

end SimGlue

variable [lang.Structure M] [Finite B]

/-- Direct interface for the inherited tuples and the mixed similarity rule.
The old structure supplies its node laws already at height zero. -/
theorem step_nodes (f : A ↪[lang] M) (g : B → M)
    (old : ∀ h, FiniteLaws h A MapBlockLaws) {k : ℕ} (R : Construction.Good k B)
    (right : (diagram k (id : B → B)).Matches g)
    (orders : ∀ b, InOrder b → g b ∈ Set.range f)
    (closedR : ClosedThrough k (g ⁻¹' Set.range f))
    (closedL : ClosedThrough k (f ⁻¹' Set.range g))
    (O : OrderLaws M)
    (sort : ∀ t x, InSort t x ↔ EitherOne f g t.symbol x)
    (par : ∀ i x y, Parent i x y ↔ EitherTwo f g (parentSymbol i) x y)
    (sim : ∀ i x y u, Similarity i x y u ↔ EitherThree f g (similaritySymbol i) x y u ∨
      (¬ Together f g x y ∧ mixed f g i x y u)) : NodeLaws M := by
  have P : SimGlue.Setup k f g :=
    ⟨(old 0).nodes,R,f.injective,right.1,fun r a => f.map_rel r a,
      fun _ b mem => right.2 ⟨_,mem⟩ b,orders,closedR,closedL,O,sort,par,sim⟩
  exact P.nodes

/-- Equivalent interface with the three alternatives for similarity expanded. -/
theorem nodeLaws (f : A ↪[lang] M) (g : B → M)
    (old : ∀ h, FiniteLaws h A MapBlockLaws) {k : ℕ} (R : Construction.Good k B)
    (right : (diagram k (id : B → B)).Matches g)
    (orders : ∀ b, InOrder b → g b ∈ Set.range f)
    (closedR : ClosedThrough k (g ⁻¹' Set.range f))
    (closedL : ClosedThrough k (f ⁻¹' Set.range g))
    (O : OrderLaws M)
    (sort : ∀ t x, InSort t x ↔
      (∃ a, x = f a ∧ InSort t a) ∨ (∃ b, x = g b ∧ InSort t b))
    (par : ∀ i x y, Parent i x y ↔
      (∃ a b, x = f a ∧ y = f b ∧ Parent i a b) ∨
      (∃ a b, x = g a ∧ y = g b ∧ Parent i a b))
    (sim : ∀ i x y u, Similarity i x y u ↔
      (∃ a b c, x = f a ∧ y = f b ∧ u = f c ∧ Similarity i a b c) ∨
      (∃ a b c, x = g a ∧ y = g b ∧ u = g c ∧ Similarity i a b c) ∨
      (¬ Together f g x y ∧ mixed f g i x y u)) : NodeLaws M :=
  step_nodes f g old R right orders closedR closedL O sort par
    (fun i x y u => (sim i x y u).trans or_assoc.symm)

end VCSimpler.FO.Auxiliary.FaceWeight
