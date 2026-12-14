module

public import VCSimpler.FO.AuxiliaryMixed

/-! # Reading the relations in the pasted diagram -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction
open UnsignedCode.ForRule (pack tableSymbol)

variable {A B M : Type} [lang.Structure A] [lang.Structure B] {h k i n m : ℕ}
  {f : A → M} {g : B → M} {top : M} {s : ℕ → M → M → M → Prop}

namespace Paste

structure Read (h k : ℕ) (f : A → M) (g : B → M) (top : M)
    (s : ℕ → M → M → M → Prop) [lang.Structure M] : Prop extends Pasted h k f g top where
  raw : ∀ {n} (r : lang.Relations n) (v : Fin n → M),
    RelMap r v ↔ FromSide f r v ∨ FromSide g r v ∨ extra f g top s v (tag r.val)
  sim_height : ∀ i x y u, s i x y u → i < k

variable [lang.Structure M] (P : Read h k f g top s)
include P

namespace Read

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

theorem th (i : ℕ) (x : M) : Threshold i x ↔ ∃ a, x = f a ∧ Threshold i a := by
  rw [P.threshold]
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨b,rfl,hb⟩)
  · exact h
  obtain ⟨a,e⟩ := P.orders _ (P.right.laws.order.threshold_mem i b hb)
  refine ⟨a,e.symm,?_⟩
  exact (P.agree (thresholdSymbol i) (P.right.supported _ _ hb) ![a] ![b]
    (by funext j; fin_cases j; exact e)).mpr hb

theorem ord (x : M) : InOrder x ↔ (∃ a, x = f a ∧ InOrder a) ∨ x = top := by
  rw [InOrder,InSort,P.raw,FromSide.r1,FromSide.r1,
    show tag SortTag.order.symbol.val = .ord from rfl,extra]
  constructor
  · rintro (l|⟨b,rfl,hb⟩|e)
    · exact .inl l
    · obtain ⟨a,ea⟩ := P.orders b hb
      exact .inl ⟨a,ea.symm,(P.agree _ (P.right.supported _ _ hb) ![a] ![b]
        (by funext j; fin_cases j; exact ea)).mpr hb⟩
    · exact .inr (congrFun (eq_of_heq (Sigma.mk.inj e).2) 0)
  · rintro (l|rfl)
    · exact .inl l
    · exact .inr (.inr rfl)

theorem lt (x y : M) :
    Below x y ↔ (∃ a b, x = f a ∧ y = f b ∧ Below a b) ∨
      (∃ a, x = f a ∧ y = top ∧ InOrder a) := by
  rw [Below,P.raw,FromSide.r2,FromSide.r2,show tag ltSymbol.val = .lt from rfl,extra]
  constructor
  · rintro (l|⟨b,c,rfl,rfl,hb⟩|⟨a,ha,e⟩)
    · exact .inl l
    · obtain ⟨a,ea⟩ := P.orders b (P.right.laws.order.typed b c hb).1
      obtain ⟨d,ed⟩ := P.orders c (P.right.laws.order.typed b c hb).2
      exact .inl ⟨a,d,ea.symm,ed.symm,(P.agree _ (P.right.supported _ _ hb) ![a,d] ![b,c]
        (by funext j; fin_cases j; exact ea; exact ed)).mpr hb⟩
    · have eq := eq_of_heq (Sigma.mk.inj e).2
      exact .inr ⟨a,congrFun eq 0,congrFun eq 1,ha⟩
  · rintro (l | ⟨a,rfl,rfl,ha⟩)
    · exact .inl l
    · exact .inr (.inr ⟨a,ha,rfl⟩)

theorem sim (i : ℕ) (x y u : M) : Similarity i x y u ↔
    EitherThree f g (similaritySymbol i) x y u ∨ (¬ Together f g x y ∧ s i x y u) := by
  rw [Similarity,P.raw,FromSide.r3,FromSide.r3,
    show tag (similaritySymbol i).val = .sim i by cases i <;> rfl,extra,← or_assoc]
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
    show tag (weightSymbol i).val = .wt i by cases i <;> rfl,extra,← or_assoc,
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
  rw [transfer,P.raw,e,extra]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,w,b,d,eq⟩
    obtain ⟨rfl,rfl,rfl⟩ := FromSide.unpack (eq_of_heq (Sigma.mk.inj eq).2)
    exact ⟨d,rfl⟩
  · rintro ⟨d,rfl⟩
    exact ⟨inferInstance,z,a,d,rfl⟩

end Read
end Paste
end VCSimpler.FO.Auxiliary.Construction
