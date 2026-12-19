module

public import VCSimpler.FO.FaceWeightFull
public import VCSimpler.FO.AuxiliaryMixed

/-! # Provisional weights on the union of the old carrier and a request

Pairs lying in a common piece keep its weight. For a shared pair the
right weight is an old order value, so reflection along the embedding
identifies it with the old weight. Mixed pairs start at threshold zero.
-/

@[expose] public section
namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction Restriction

variable {A B M : Type} [lang.Structure A] [lang.Structure B] [lang.Structure M]

private theorem step_weight_gap (j : A → M)
    (send : ∀ {m} (r : lang.Relations m) (a : Fin m → A), RelMap r a → RelMap r (j ∘ a))
    {i : ℕ} {u : A} (gap : Threshold 0 u ∨ ∃ t, Threshold (i+1) t ∧ Below t u) :
    Threshold 0 (j u) ∨ ∃ t, Threshold (i+1) t ∧ Below t (j u) := by
  have th (n) (x) (hx : Threshold n x) : Threshold n (j x) := by
    have e := send (thresholdSymbol n) ![x] hx
    rwa [show j ∘ ![x] = ![j x] by funext k; fin_cases k; rfl] at e
  rcases gap with zero | ⟨t,ht,lt⟩
  · exact .inl (th _ _ zero)
  refine .inr ⟨j t,th _ _ ht,?_⟩
  have e := send ltSymbol ![t,u] lt
  rwa [show j ∘ ![t,u] = ![j t,j u] by funext k; fin_cases k <;> rfl] at e

/-- The provisional rule satisfies S2 at all levels, even above the
request height. Only the old weight laws and the right diagram are
needed to compare the weights on the overlap. -/
theorem step_weights (f : A ↪[lang] M) (g : B → M) (o : OrderLaws A)
    (old : ∀ h, FiniteLaws h A MapBlockLaws) {k : ℕ} (R : Construction.Good k B)
    (right : (diagram k (id : B → B)).Matches g)
    (orders : ∀ b, InOrder b → g b ∈ Set.range f)
    (sort : ∀ (t : SortTag) (x : M), InSort t x ↔
      (∃ a, x = f a ∧ InSort t a) ∨ (∃ b, x = g b ∧ InSort t b))
    (wt : ∀ i x y u, Weight i x y u ↔
      (∃ a b c, x = f a ∧ y = f b ∧ u = f c ∧ Weight i a b c) ∨
      (∃ a b c, x = g a ∧ y = g b ∧ u = g c ∧ Weight i a b c) ∨
      (¬ Together f g x y ∧ Vertex i x ∧ Vertex i y ∧ u = f (o.value 0))) :
    WeightLaws M := by
  have W := (old 0).weights
  have V := R.laws.weights
  have leftVertex (i) (a : A) : Vertex i (f a) ↔ Vertex i a := by
    have e := f.map_rel (SortTag.vertices i).symbol ![a]
    rwa [show f ∘ ![a] = ![f a] by funext j; fin_cases j; rfl] at e
  have rightVertex (i) (hi : i < k) (b : B) : Vertex i (g b) ↔ Vertex i b := by
    have mem : ⟨1,(SortTag.vertices i).symbol⟩ ∈ unmarkedSymbols k := by
      rw [mem_unmarkedSymbols]
      cases i <;> exact ⟨hi,by intro e; cases e⟩
    have e : RelMap (SortTag.vertices i).symbol (g ∘ ![b]) ↔ Vertex i b :=
      right.2 ⟨_,mem⟩ ![b]
    rwa [show g ∘ ![b] = ![g b] by funext j; fin_cases j; rfl] at e
  have leftWeight (i) (a b : A) (u : M) (hw : Weight i (f a) (f b) u) :
      ∃ c, u = f c ∧ Weight i a b c := by
    have mem : u ∈ Set.range f := by
      rcases (wt _ _ _ _).mp hw with ⟨_,_,c,_,_,rfl,_⟩ | ⟨_,_,c,_,_,rfl,hc⟩ | ⟨bad,_⟩
      · exact Set.mem_range_self _
      · exact orders c (V.typed _ _ _ _ hc).2.2.2
      · exact (bad (.inl ⟨Set.mem_range_self _,Set.mem_range_self _⟩)).elim
    obtain ⟨c,rfl⟩ := mem
    refine ⟨c,rfl,(f.map_rel (weightSymbol i) ![a,b,c]).mp ?_⟩
    rwa [show f ∘ ![a,b,c] = ![f a,f b,f c] by funext j; fin_cases j <;> rfl]
  constructor
  · intro i x y vx vy ne
    by_cases left : x ∈ Set.range f ∧ y ∈ Set.range f
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := left
      obtain ⟨c,w⟩ := W.total i a b ((leftVertex _ _).mp vx) ((leftVertex _ _).mp vy)
        (fun eq => ne (congrArg f eq))
      exact ⟨f c,(wt _ _ _ _).mpr (.inl ⟨a,b,c,rfl,rfl,rfl,w⟩)⟩
    by_cases joint : Together f g x y
    · have hi : i < k := by
        by_contra off
        have inside (z : M) (v : Vertex i z) : z ∈ Set.range f := by
          rcases (sort (.vertices i) z).mp v with ⟨a,rfl,_⟩ | ⟨b,_,vb⟩
          · exact Set.mem_range_self _
          · exact (off (R.vertex i b vb)).elim
        exact left ⟨inside _ vx,inside _ vy⟩
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := Or.resolve_left joint left
      obtain ⟨c,w⟩ := V.total i a b ((rightVertex i hi _).mp vx) ((rightVertex i hi _).mp vy)
        (fun eq => ne (congrArg g eq))
      exact ⟨g c,(wt _ _ _ _).mpr (.inr (.inl ⟨a,b,c,rfl,rfl,rfl,w⟩))⟩
    exact ⟨_,(wt _ _ _ _).mpr (.inr (.inr ⟨joint,vx,vy,rfl⟩))⟩
  · intro i x y u hw
    rcases (wt _ _ _ _).mp hw with ⟨a,b,c,rfl,rfl,rfl,w⟩ |
        ⟨a,b,c,rfl,rfl,rfl,w⟩ | ⟨apart,vx,vy,rfl⟩
    · obtain ⟨va,vb,ne,oc⟩ := W.typed _ _ _ _ w
      exact ⟨(leftVertex _ _).mpr va,(leftVertex _ _).mpr vb,
        f.toEmbedding.injective.ne ne,(sort .order _).mpr (.inl ⟨c,rfl,oc⟩)⟩
    · obtain ⟨va,vb,ne,oc⟩ := V.typed _ _ _ _ w
      exact ⟨(sort (.vertices i) _).mpr (.inr ⟨a,rfl,va⟩),
        (sort (.vertices i) _).mpr (.inr ⟨b,rfl,vb⟩),right.1.ne ne,
        (sort .order _).mpr (.inr ⟨c,rfl,oc⟩)⟩
    refine ⟨vx,vy,?_,(sort .order _).mpr (.inl
      ⟨_,rfl,o.threshold_mem _ _ (o.threshold_value 0)⟩)⟩
    rintro rfl
    rcases (sort (.vertices i) _).mp vx with ⟨a,rfl,_⟩ | ⟨b,rfl,_⟩
    · exact apart (.inl ⟨Set.mem_range_self _,Set.mem_range_self _⟩)
    · exact apart (.inr ⟨Set.mem_range_self _,Set.mem_range_self _⟩)
  · intro i x y u hw
    apply (wt _ _ _ _).mpr
    rcases (wt _ _ _ _).mp hw with ⟨a,b,c,rfl,rfl,rfl,w⟩ |
        ⟨a,b,c,rfl,rfl,rfl,w⟩ | ⟨apart,vx,vy,rfl⟩
    · exact .inl ⟨b,a,c,rfl,rfl,rfl,W.symm _ _ _ _ w⟩
    · exact .inr (.inl ⟨b,a,c,rfl,rfl,rfl,V.symm _ _ _ _ w⟩)
    exact .inr (.inr ⟨fun t => apart (Or.imp And.symm And.symm t),vy,vx,rfl⟩)
  · intro i x y u v hu hv
    by_cases left : x ∈ Set.range f ∧ y ∈ Set.range f
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := left
      obtain ⟨c,rfl,w⟩ := leftWeight i a b u hu
      obtain ⟨d,rfl,t⟩ := leftWeight i a b v hv
      exact congrArg f (W.unique _ _ _ _ _ w t)
    by_cases joint : Together f g x y
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := Or.resolve_left joint left
      have inv (z) (hw : Weight i (g a) (g b) z) : ∃ c, z = g c ∧ Weight i a b c := by
        rcases (wt _ _ _ _).mp hw with ⟨p,q,_,ep,eq,_⟩ | ⟨p,q,c,ep,eq,ez,w⟩ | ⟨bad,_⟩
        · exact (left ⟨⟨p,ep.symm⟩,⟨q,eq.symm⟩⟩).elim
        · obtain rfl := right.1 ep
          obtain rfl := right.1 eq
          exact ⟨c,ez,w⟩
        · exact (bad joint).elim
      obtain ⟨c,rfl,w⟩ := inv u hu
      obtain ⟨d,rfl,t⟩ := inv v hv
      exact congrArg g (V.unique _ _ _ _ _ w t)
    have mixed (z) (hw : Weight i x y z) : z = f (o.value 0) := by
      rcases (wt _ _ _ _).mp hw with ⟨p,q,_,ep,eq,_⟩ | ⟨p,q,_,ep,eq,_⟩ | ⟨_,_,_,ez⟩
      · exact (joint (.inl ⟨⟨p,ep.symm⟩,⟨q,eq.symm⟩⟩)).elim
      · exact (joint (.inr ⟨⟨p,ep.symm⟩,⟨q,eq.symm⟩⟩)).elim
      · exact ez
    exact (mixed u hu).trans (mixed v hv).symm
  · intro i x y u hw
    rcases (wt _ _ _ _).mp hw with ⟨a,b,c,rfl,rfl,rfl,w⟩ |
        ⟨a,b,c,rfl,rfl,rfl,w⟩ | ⟨_,_,_,rfl⟩
    · exact step_weight_gap f (fun r t => (f.map_rel r t).mpr) (W.gap _ _ _ _ w)
    · exact step_weight_gap g (fun r t hr => (right.2 ⟨⟨_,r⟩,R.supported r t hr⟩ t).mpr hr)
        (V.gap _ _ _ _ w)
    left
    have e := (f.map_rel (thresholdSymbol 0) ![o.value 0]).mpr (o.threshold_value 0)
    rwa [show f ∘ ![o.value 0] = ![f (o.value 0)] by funext j; fin_cases j; rfl] at e

end VCSimpler.FO.Auxiliary.FaceWeight
