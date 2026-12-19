module

public import VCSimpler.FO.FaceWeightFull
public import VCSimpler.FO.AuxiliaryRequestPaste

/-! # Adding one point without increasing the order

At mixed inputs a selector is undefined. Mixed vertex pairs temporarily
have weight t₀. The only other mixed tuples specify similarities.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction Restriction
open UnsignedCode.ForRule (pack tableSymbol)
open Construction.Paste (Tag tag NewInput CommonInput)

noncomputable section
variable {A B M : Type} [lang.Structure A] [lang.Structure B] {n k : ℕ}

namespace FixedOrder

def extra (f : A → M) (g : B → M) (top : M) (s : ℕ → M → M → M → Prop)
    (v : Fin n → M) : Tag → Prop
  | .ord | .lt | .other => False
  | .sim i => Paste.extra f g top s v (.sim i)
  | .wt i => Paste.extra f g top s v (.wt i)
  | .tr i => Paste.extra f g top s v (.tr i)

@[instance_reducible] def model (f : A → M) (g : B → M) (top : M)
    (s : ℕ → M → M → M → Prop) : lang.Structure M where
  RelMap r v := FromSide f r v ∨ FromSide g r v ∨ extra f g top s v (tag r.val)

variable {f : A → M} {g : B → M} {top : M} {s : ℕ → M → M → M → Prop}

private theorem no_extra {v : Fin n → M} {t : Tag}
    (h : extra f g top s v t) :
    ¬ (Set.range v ⊆ Set.range f ∨ Set.range v ⊆ Set.range g) := by
  have inside {x y : M} (hx : x ∈ Set.range v) (hy : y ∈ Set.range v)
      (h : Set.range v ⊆ Set.range f ∨ Set.range v ⊆ Set.range g) : Together f g x y :=
    h.imp (fun h => ⟨h hx,h hy⟩) (fun h => ⟨h hx,h hy⟩)
  cases t with
  | ord | lt | other => exact False.elim h
  | sim =>
    obtain ⟨x,y,u,m,_,e⟩ := h
    cases e
    exact fun h => m (inside ⟨0,rfl⟩ ⟨1,rfl⟩ h)
  | wt =>
    obtain ⟨x,y,m,_,_,e⟩ := h
    cases e
    exact fun h => m (inside ⟨0,rfl⟩ ⟨1,rfl⟩ h)
  | tr i =>
    obtain ⟨_,z,a,hz,e⟩ := h
    cases e
    have hz' : z ∈ Set.range (transferPack i z a (fun _ => z)) :=
      ⟨Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)), by simp [transferPack]⟩
    have ha : Set.range a ⊆ Set.range (transferPack i z a (fun _ => z)) :=
      Set.range_subset_iff.mpr fun j =>
        ⟨Fin.castAdd _ (Fin.natAdd 1 j),by simp [transferPack]⟩
    exact fun h => h.elim (fun h => hz.2.2.1 ⟨h hz',ha.trans h⟩)
      (fun h => hz.2.2.2 ⟨h hz',ha.trans h⟩)

structure Read (f : A → M) (g : B → M) (top : M)
    (s : ℕ → M → M → M → Prop) [lang.Structure M] : Prop where
  raw : ∀ {n} (r : lang.Relations n) (v : Fin n → M),
    RelMap r v ↔ FromSide f r v ∨ FromSide g r v ∨ extra f g top s v (tag r.val)

theorem read : letI := model f g top s; Read f g top s := by
  let _ := model f g top s
  exact ⟨fun _ _ => Iff.rfl⟩

variable [lang.Structure M] (P : Read f g top s)
include P
namespace Read

theorem left (inj : Function.Injective f) (R : Good k B)
    (agree : ∀ {n} (r : lang.Relations n), ⟨n,r⟩ ∈ unmarkedSymbols k →
      ∀ a b, f ∘ a = g ∘ b → (RelMap r a ↔ RelMap r b))
    (r : lang.Relations n) (a : Fin n → A) :
    RelMap r (f ∘ a) ↔ RelMap r a := by
  rw [P.raw]
  refine ⟨?_,fun h => .inl ⟨a,rfl,h⟩⟩
  rintro (⟨a',eq,ok⟩|⟨b,eq,ok⟩|bad)
  · exact (show a' = a from funext fun i => inj (congrFun eq.symm i)) ▸ ok
  · exact (agree r (R.supported _ _ ok) a b eq).mpr ok
  · exact (no_extra bad (.inl (Set.range_comp_subset_range a f))).elim

theorem right (inj : Function.Injective g)
    (agree : ∀ {n} (r : lang.Relations n), ⟨n,r⟩ ∈ unmarkedSymbols k →
      ∀ a b, f ∘ a = g ∘ b → (RelMap r a ↔ RelMap r b)) :
    (diagram k (id : B → B)).Matches g := by
  refine ⟨inj,fun r b => ?_⟩
  change RelMap r.val.2 (g ∘ b) ↔ RelMap r.val.2 b
  rw [P.raw]
  refine ⟨?_,fun h => .inr (.inl ⟨b,rfl,h⟩)⟩
  rintro (⟨a,eq,ok⟩|⟨b',eq,ok⟩|bad)
  · exact (agree _ r.property a b eq.symm).mp ok
  · exact (show b' = b from funext fun i => inj (congrFun eq.symm i)) ▸ ok
  · exact (no_extra bad (.inr (Set.range_comp_subset_range b g))).elim

theorem unary (r : lang.Relations 1) (e : tag r.val = .other) (x : M) :
    RelMap r ![x] ↔ EitherOne f g r x := by
  rw [P.raw,FromSide.r1,FromSide.r1,e,extra,or_false]
  rfl

theorem nd (i : ℕ) (x : M) : Node i x ↔ EitherOne f g (.nodes i : SortTag).symbol x :=
  P.unary _ (by cases i <;> rfl) _

theorem vert (i : ℕ) (x : M) : Vertex i x ↔ EitherOne f g (.vertices i : SortTag).symbol x :=
  P.unary _ (by cases i <;> rfl) _

theorem threshold (i : ℕ) (x : M) : Threshold i x ↔ EitherOne f g (thresholdSymbol i) x :=
  P.unary _ (by match i with | 0 | 1 | _+2 => rfl) _

theorem par (i : ℕ) (x y : M) : Parent i x y ↔ EitherTwo f g (parentSymbol i) x y := by
  rw [Parent,P.raw,FromSide.r2,FromSide.r2,
    show tag (parentSymbol i).val = .other from rfl,extra,or_false]
  rfl


theorem sorts (t : SortTag) (x : M) : InSort t x ↔ EitherOne f g t.symbol x := by
  cases t with
  | order =>
    rw [InSort,P.raw,FromSide.r1,FromSide.r1,
      show tag SortTag.order.symbol.val = .ord from rfl,extra,or_false]
    rfl
  | nodes i => exact P.nd i x
  | vertices i => exact P.vert i x

theorem lt (x y : M) : Below x y ↔ EitherTwo f g ltSymbol x y := by
  rw [Below,P.raw,FromSide.r2,FromSide.r2,
    show tag ltSymbol.val = .lt from rfl,extra,or_false]
  rfl

theorem sim (i : ℕ) (x y u : M) : Similarity i x y u ↔
    EitherThree f g (similaritySymbol i) x y u ∨ (¬ Together f g x y ∧ s i x y u) := by
  rw [Similarity,P.raw,FromSide.r3,FromSide.r3,
    show tag (similaritySymbol i).val = .sim i by cases i <;> rfl,extra,Paste.extra,← or_assoc]
  apply or_congr Iff.rfl
  refine ⟨?_,fun r => ⟨x,y,u,r.1,r.2,rfl⟩⟩
  rintro ⟨a,b,c,t,e,eq⟩
  have eq' := eq_of_heq (Sigma.mk.inj eq).2
  obtain rfl : x = a := congrFun eq' 0
  obtain rfl : y = b := congrFun eq' 1
  obtain rfl : u = c := congrFun eq' 2
  exact ⟨t,e⟩

theorem wt (i : ℕ) (x y u : M) : Weight i x y u ↔
    EitherThree f g (weightSymbol i) x y u ∨
    (¬ Together f g x y ∧ Vertex i x ∧ Vertex i y ∧ u = top) := by
  rw [Weight,P.raw,FromSide.r3,FromSide.r3,
    show tag (weightSymbol i).val = .wt i by cases i <;> rfl,extra,Paste.extra,← or_assoc,
    P.vert,P.vert]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨a,b,t,v,w,eq⟩
    have eq' := eq_of_heq (Sigma.mk.inj eq).2
    obtain rfl : x = a := congrFun eq' 0
    obtain rfl : y = b := congrFun eq' 1
    exact ⟨t,v,w,congrFun eq' 2⟩
  · rintro ⟨t,v,w,rfl⟩
    exact ⟨x,y,t,v,w,rfl⟩

theorem row [NeZero n] (a : Family n (width n) M) (u v : M) :
    Row n a u v ↔ FromSide f (tableSymbol .factorial n) (pack .factorial a u v) ∨
      FromSide g (tableSymbol .factorial n) (pack .factorial a u v) := by
  have e : tag (tableSymbol .factorial n).val = .other := by
    cases n with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ m => cases m <;> rfl
  rw [Row,P.raw,e,extra,or_false]

theorem tr [NeZero n] (z : M) (a y) :
    transfer n z a y ↔ FromSide f (transferSymbol n) (transferPack n z a y) ∨
      FromSide g (transferSymbol n) (transferPack n z a y) ∨
      (NewInput f g n z a ∧ y = fun _ => z) := by
  have e : tag (transferSymbol n).val = .tr n := by
    cases n with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ => rfl
  rw [transfer,P.raw,e,extra,Paste.extra]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,w,b,d,eq⟩
    obtain ⟨rfl,rfl,rfl⟩ := FromSide.unpack (eq_of_heq (Sigma.mk.inj eq).2)
    exact ⟨d,rfl⟩
  · rintro ⟨d,rfl⟩
    exact ⟨inferInstance,z,a,d,rfl⟩

theorem transfer_rule (o : OrderLaws M) (m : ℕ) [NeZero m] (z : M) (a b) :
    transfer m z a b ↔
      FromSide f (transferSymbol m) (transferPack m z a b) ∨
      FromSide g (transferSymbol m) (transferPack m z a b) ∨
      (MapClause.Active m z a (o.value 1) ∧ ¬ CommonInput f z a ∧ ¬ CommonInput g z a ∧
        b = fun _ => z) := by
  rw [P.tr]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨⟨node,⟨t,th,row⟩,l,r⟩,eq⟩
    obtain rfl : t = o.value 1 := (o.threshold_iff 1 t).mp ((P.threshold _ _).mpr th)
    exact ⟨⟨(P.nd _ _).mpr node,o.threshold_value 1,(P.row _ _ _).mpr row⟩,l,r,eq⟩
  · rintro ⟨⟨node,th,row⟩,l,r,eq⟩
    exact ⟨⟨(P.nd _ _).mp node,⟨_,(P.threshold _ _).mp th,(P.row _ _ _).mp row⟩,l,r⟩,eq⟩

end Read
end FixedOrder
end
end VCSimpler.FO.Auxiliary.FaceWeight
