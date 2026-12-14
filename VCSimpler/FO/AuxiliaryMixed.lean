module

public import VCSimpler.FO.AuxiliaryRelations

/-! # The mixed tuples in an S5 extension

The old relations are retained on either side. We add a largest order
value, use it as the weight across the pieces, insert the prescribed
mixed similarities and make mixed selectors undefined.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction
open UnsignedCode.ForRule (pack tableSymbol)

variable {A B M : Type} [lang.Structure A] [lang.Structure B] {h k i n m : ℕ}
  {f : A → M} {g : B → M} {top : M}

namespace FromSide

theorem r1 (r : lang.Relations 1) (x : M) :
    FromSide f r ![x] ↔
    ∃ a, x = f a ∧ RelMap r ![a] := by
  constructor
  · rintro ⟨a,e,t⟩
    refine ⟨a 0,congrFun e 0,?_⟩
    rwa [show ![a 0] = a by funext j; fin_cases j; rfl]
  · rintro ⟨a,rfl,t⟩
    exact ⟨![a],by funext j; fin_cases j; rfl,t⟩

theorem r2 (r : lang.Relations 2) (x y : M) :
    FromSide f r ![x,y] ↔
    ∃ a b, x = f a ∧ y = f b ∧ RelMap r ![a,b] := by
  constructor
  · rintro ⟨a,e,t⟩
    refine ⟨a 0,a 1,congrFun e 0,congrFun e 1,?_⟩
    rwa [show ![a 0,a 1] = a by funext j; fin_cases j <;> rfl]
  · rintro ⟨a,b,rfl,rfl,t⟩
    exact ⟨![a,b],by funext j; fin_cases j <;> rfl,t⟩

theorem r3 (r : lang.Relations 3) (x y u : M) :
    FromSide f r ![x,y,u] ↔
    ∃ a b c, x = f a ∧ y = f b ∧ u = f c ∧ RelMap r ![a,b,c] := by
  constructor
  · rintro ⟨a,e,t⟩
    refine ⟨a 0,a 1,a 2,congrFun e 0,congrFun e 1,congrFun e 2,?_⟩
    rwa [show ![a 0,a 1,a 2] = a by funext j; fin_cases j <;> rfl]
  · rintro ⟨a,b,c,rfl,rfl,rfl,t⟩
    exact ⟨![a,b,c],by funext j; fin_cases j <;> rfl,t⟩

theorem row [NeZero m] {a : Family m (width m) M} {u v : M}
    (h : FromSide f (tableSymbol .factorial m) (pack .factorial a u v)) :
    ∃ b : Family m (width m) A, ∃ x y, a = (fun i => f ∘ b i) ∧
      u = f x ∧ v = f y ∧ Row m b x y := by
  obtain ⟨b,e,t⟩ := h
  refine ⟨fun i j => b (RowTyping.pos m i j), b (RowTyping.out m 0), b (RowTyping.out m 1),
    ?_,?_,?_,?_⟩
  · funext i j
    simpa only [pack,RowTyping.pos,Function.uncurry, Fin.append_left,
      Equiv.symm_apply_apply, Function.comp_apply] using congrFun e (RowTyping.pos m i j)
  · simpa [pack,RowTyping.out] using congrFun e (RowTyping.out m 0)
  · simpa [pack,RowTyping.out] using congrFun e (RowTyping.out m 1)
  · rwa [Row,RowTyping.pack_raw]

theorem packed {α β : Type} (f : α → β) (z : α) (a : Fin (width m) → α)
    (y : Fin (width (m+1)) → α) :
    transferPack m (f z) (f ∘ a) (f ∘ y) = f ∘ transferPack m z a y := by
  funext i
  cases i using Fin.addCases with
  | left i => cases i using Fin.addCases <;> simp [transferPack]
  | right i => simp [transferPack]

theorem unpack {α : Type} {z w : α} {a b : Fin (width m) → α}
    {y r : Fin (width (m+1)) → α}
    (e : transferPack m z a y = transferPack m w b r) : z = w ∧ a = b ∧ y = r := by
  refine ⟨?_, funext fun i => ?_, funext fun i => ?_⟩
  · simpa [transferPack] using congrFun e (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))
  · simpa [transferPack] using congrFun e (Fin.castAdd _ (Fin.natAdd 1 i))
  · simpa [transferPack] using congrFun e (Fin.natAdd _ i)

theorem tr [NeZero m] {z : M} {a y}
    (t : FromSide f (transferSymbol m) (transferPack m z a y)) :
    ∃ w b r, z = f w ∧ a = f ∘ b ∧ y = f ∘ r ∧ transfer m w b r := by
  obtain ⟨v,e,h⟩ := t
  obtain ⟨w,b,r,rfl⟩ := exists_transferPack m v
  rw [← packed] at e
  obtain ⟨ex,ea,ey⟩ := unpack e
  exact ⟨w,b,r,ex,ea,ey,h⟩

end FromSide

namespace Paste
inductive Tag
  | ord | lt | sim (i : ℕ) | wt (i : ℕ) | tr (i : ℕ) | other

def levelTag (i : ℕ) : UnsignedCode.Level → Tag
  | .similarity => .sim i
  | .weight => .wt i
  | _ => .other

def tag : UnsignedCode.Symbol → Tag
  | ⟨0, .order⟩ => .ord
  | ⟨0, .lt⟩ => .lt
  | ⟨0, .initial⟩ => .other
  | ⟨1, s⟩ => levelTag 0 s
  | ⟨i+2, .inl s⟩ => levelTag (i+1) s
  | ⟨_+2, .inr .parent⟩ => .other
  | ⟨i+2, .inr .transport⟩ => .tr (i+1)

def CommonInput (f : A → M) (z : M) (a : Fin n → M) :=
  z ∈ Set.range f ∧ Set.range a ⊆ Set.range f

def NewInput (f : A → M) (g : B → M) (i : ℕ) [NeZero i]
    (z : M) (a : Fin (width i) → M) :=
  EitherOne f g (.nodes i : SortTag).symbol z ∧
  (∃ t, EitherOne f g (thresholdSymbol 1) t ∧
    (FromSide f (tableSymbol .factorial i) (pack .factorial (fun _ => a) t t) ∨
     FromSide g (tableSymbol .factorial i) (pack .factorial (fun _ => a) t t))) ∧
  ¬ CommonInput f z a ∧ ¬ CommonInput g z a

def extra (f : A → M) (g : B → M) (top : M) (s : ℕ → M → M → M → Prop)
    (v : Fin n → M) : Tag → Prop
  | .ord => (⟨n,v⟩ : Σ d : ℕ, Fin d → M) = ⟨_,![top]⟩
  | .lt => ∃ a, InOrder a ∧ (⟨n,v⟩ : Σ d : ℕ, Fin d → M) = ⟨_,![f a,top]⟩
  | .sim i => ∃ x y u, ¬ Together f g x y ∧ s i x y u ∧ (⟨n,v⟩ : Σ d : ℕ, Fin d → M) = ⟨_,![x,y,u]⟩
  | .wt i => ∃ x y, ¬ Together f g x y ∧ EitherOne f g (.vertices i : SortTag).symbol x ∧
      EitherOne f g (.vertices i : SortTag).symbol y ∧ (⟨n,v⟩ : Σ d : ℕ, Fin d → M) = ⟨_,![x,y,top]⟩
  | .tr i => ∃ _ : NeZero i, ∃ z a, NewInput f g i z a ∧
      (⟨n,v⟩ : Σ d : ℕ, Fin d → M) = ⟨_,(transferPack i z a (fun _ => z))⟩
  | .other => False

@[instance_reducible] def model (f : A → M) (g : B → M) (top : M)
    (s : ℕ → M → M → M → Prop) : lang.Structure M where
  RelMap r v := FromSide f r v ∨ FromSide g r v ∨ extra f g top s v (tag r.val)

variable {s : ℕ → M → M → M → Prop}

theorem no_extra (P : Span h k f g top) {v : Fin n → M} {t : Tag}
    (h : extra f g top s v t) :
    ¬ (Set.range v ⊆ Set.range f ∨ Set.range v ⊆ Set.range g) := by
  have inside {x y : M} (hx : x ∈ Set.range v) (hy : y ∈ Set.range v)
      (h : Set.range v ⊆ Set.range f ∨ Set.range v ⊆ Set.range g) : Together f g x y :=
    h.imp (fun h => ⟨h hx,h hy⟩) (fun h => ⟨h hx,h hy⟩)
  have out (ht : top ∈ Set.range v) :
      ¬ (Set.range v ⊆ Set.range f ∨ Set.range v ⊆ Set.range g) :=
    fun h => h.elim (fun h => P.notLeft (h ht)) (fun h => P.notRight (h ht))
  cases t with
  | ord =>
    cases h
    exact out ⟨0,rfl⟩
  | lt =>
    obtain ⟨a,_,e⟩ := h
    cases e
    exact out ⟨1,rfl⟩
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
  | other => exact False.elim h

theorem pasted (P : Span h k f g top) :
    letI := model f g top s; Pasted h k f g top := by
  let _ := model f g top s
  refine ⟨P,fun _ _ h => .inl ⟨_,rfl,h⟩,fun _ _ h => .inr (.inl ⟨_,rfl,h⟩),?_,?_⟩
  · intro n r v hv
    exact hv.imp_right fun he => he.resolve_right fun e =>
      no_extra P e (.inl (Set.range_comp_subset_range v f))
  · intro n r v hv
    exact hv.imp_right fun he => he.resolve_right fun e =>
      no_extra P e (.inr (Set.range_comp_subset_range v g))

end Paste
end VCSimpler.FO.Auxiliary.Construction
