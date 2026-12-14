module

public import VCSimpler.FO.AuxiliaryPasteOrder

/-! # Vertex weights and rows in the auxiliary amalgam -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction.Paste.Read
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction

variable {A B M : Type} [lang.Structure A] [lang.Structure B] [lang.Structure M]
  {h k i n : ℕ} {f : A → M} {g : B → M} {top : M} {s : ℕ → M → M → M → Prop}
  (P : Read h k f g top s)
include P

theorem unaryL (r : lang.Relations 1) (a : A) : RelMap r ![f a] ↔ RelMap r ![a] := by
  have t := P.atLeft r ![a]
  rwa [show f ∘ ![a] = ![f a] by funext j; fin_cases j; rfl] at t

theorem unaryR (r : lang.Relations 1) (b : B) (m : ⟨1,r⟩ ∈ unmarkedSymbols k) :
    RelMap r ![g b] ↔ RelMap r ![b] := by
  have t := P.atRight r ![b] m
  rwa [show g ∘ ![b] = ![g b] by funext j; fin_cases j; rfl] at t

theorem belowRight {x y : B} (t : Below x y) : Below (g x) (g y) := by
  have r := P.ofRight ltSymbol ![x,y] t
  rwa [show g ∘ ![x,y] = ![g x,g y] by funext j; fin_cases j <;> rfl] at r

theorem thresholdRight {i : ℕ} {b : B} (t : Threshold i b) : Threshold i (g b) :=
  (P.threshold _ _).mpr (.inr ⟨_,rfl,t⟩)

theorem wtLeft (i : ℕ) (x y u : A) : Weight i (f x) (f y) (f u) ↔ Weight i x y u := by
  have t := P.atLeft (weightSymbol i) ![x,y,u]
  rwa [show f ∘ ![x,y,u] = ![f x,f y,f u] by funext j; fin_cases j <;> rfl] at t

theorem total (i) (x y : M) (vx : Vertex i x) (vy : Vertex i y) (ne : x ≠ y) :
    ∃ u, Weight i x y u := by
  by_cases joint : Together f g x y
  · by_cases l : x ∈ Set.range f ∧ y ∈ Set.range f
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := l
      obtain ⟨u,e⟩ := P.left.laws.weights.total i a b
        ((P.unaryL _ _).mp vx) ((P.unaryL _ _).mp vy) (fun e => ne (congrArg f e))
      exact ⟨_,(P.wtLeft _ _ _ _).mpr e⟩
    have lt : i < k := by
      by_contra d
      exact l ⟨(P.vertex _ _ vx).resolve_right (fun h => d h.1),
        (P.vertex _ _ vy).resolve_right (fun h => d h.1)⟩
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := Or.resolve_left joint l
    have m : ⟨1,(SortTag.vertices i).symbol⟩ ∈ unmarkedSymbols k := by
      rw [mem_unmarkedSymbols]
      cases i <;> exact ⟨lt,by intro e; cases e⟩
    obtain ⟨u,e⟩ := P.right.laws.weights.total i a b
      ((P.unaryR _ _ m).mp vx) ((P.unaryR _ _ m).mp vy) (fun e => ne (congrArg g e))
    exact ⟨_,(P.wt _ _ _ _).mpr (.inl (.inr ⟨_,_,_,rfl,rfl,rfl,e⟩))⟩
  · exact ⟨_,(P.wt _ _ _ _).mpr (.inr ⟨joint,vx,vy,rfl⟩)⟩

theorem weightTyped (i) (x y u : M) (orig : Weight i x y u) :
    Vertex i x ∧ Vertex i y ∧ x ≠ y ∧ InOrder u := by
  rcases (P.wt _ _ _ _).mp orig with (⟨a,b,c,rfl,rfl,rfl,e⟩|⟨a,b,c,rfl,rfl,rfl,e⟩) |
    ⟨apart,hx,hy,rfl⟩
  · obtain ⟨vx,vy,ne,hu⟩ := P.left.laws.weights.typed i a b c e
    exact ⟨(P.vert _ _).mpr (.inl ⟨_,rfl,vx⟩), (P.vert _ _).mpr (.inl ⟨_,rfl,vy⟩),
      P.fi.ne ne, P.ordLeft hu⟩
  · obtain ⟨vx,vy,ne,hu⟩ := P.right.laws.weights.typed i a b c e
    exact ⟨(P.vert _ _).mpr (.inr ⟨_,rfl,vx⟩), (P.vert _ _).mpr (.inr ⟨_,rfl,vy⟩),
      P.gi.ne ne,(P.unaryR _ _ (P.right.supported _ _ hu)).mpr hu⟩
  · refine ⟨hx,hy,?_,P.topOrd⟩
    rintro rfl
    rcases P.vertex _ _ hx with a | ⟨_,b⟩
    · exact apart (.inl ⟨a,a⟩)
    · exact apart (.inr ⟨b,b⟩)

theorem wtOld {x y : A} {u : M} (e : Weight i (f x) (f y) u) :
    ∃ w, u = f w ∧ Weight i x y w := by
  have h : u ∈ Set.range f := by
    rcases (P.wt _ _ _ _).mp e with (⟨_,_,_,_,_,rfl,_⟩ | ⟨a,b,c,_,_,rfl,w⟩) | ⟨bad,_⟩
    · exact Set.mem_range_self _
    · exact P.orders c (P.right.laws.weights.typed _ _ _ _ w).2.2.2
    · exact (bad (.inl ⟨Set.mem_range_self _,Set.mem_range_self _⟩)).elim
  obtain ⟨w,rfl⟩ := h
  exact ⟨w,rfl,(P.wtLeft _ _ _ _).mp e⟩

theorem unique (i) (x y u v : M) (e : Weight i x y u) (d : Weight i x y v) : u = v := by
  by_cases old : x ∈ Set.range f ∧ y ∈ Set.range f
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := old
    obtain ⟨c,rfl,w⟩ := P.wtOld e
    obtain ⟨j,rfl,w'⟩ := P.wtOld d
    exact congrArg f (P.left.laws.weights.unique _ _ _ _ _ w w')
  have step (u) (e : Weight i x y u) :
      (∃ a b c, x = g a ∧ y = g b ∧ u = g c ∧ Weight i a b c) ∨
      (¬ Together f g x y ∧ u = top) := by
    rcases (P.wt _ _ _ _).mp e with (⟨a,b,_,rfl,rfl,_⟩ | w) | ⟨t,_,_,r⟩
    · exact (old ⟨Set.mem_range_self _,Set.mem_range_self _⟩).elim
    · exact .inl w
    · exact .inr ⟨t,r⟩
  rcases step u e with ⟨a,b,c,rfl,rfl,rfl,w⟩ | ⟨bad,rfl⟩
  · rcases step v d with ⟨x,y,r,ea,eb,rfl,w'⟩ | ⟨bad,_⟩
    · obtain rfl := P.gi ea
      obtain rfl := P.gi eb
      exact congrArg g (P.right.laws.weights.unique _ _ _ _ _ w w')
    · exact (bad (.inr ⟨Set.mem_range_self _,Set.mem_range_self _⟩)).elim
  · rcases step v d with ⟨_,_,_,rfl,rfl,_⟩ | ⟨_,rfl⟩
    · exact (bad (.inr ⟨Set.mem_range_self _,Set.mem_range_self _⟩)).elim
    · rfl


theorem heavy (x : M) (t : Threshold 0 x) : x ≠ top := by
  obtain ⟨a,rfl,_⟩ := (P.th _ _).mp t
  exact fun h => P.notLeft ⟨a,h⟩

theorem mixed (i) (x y : M) (hx : Vertex i x) (hy : Vertex i y)
    (hx' : x ∉ Set.range f) (hy' : y ∉ Set.range g) : Weight i x y top :=
  (P.wt _ _ _ _).mpr (.inr ⟨fun h => h.elim (fun e => hx' e.1) (fun e => hy' e.2),hx,hy,rfl⟩)

theorem weights : WeightLaws M := by
  refine ⟨P.total,P.weightTyped,?_,P.unique,?_⟩
  · intro i x y u e
    apply (P.wt _ _ _ _).mpr
    rcases (P.wt _ _ _ _).mp e with (⟨a,b,c,rfl,rfl,rfl,w⟩ | ⟨a,b,c,rfl,rfl,rfl,w⟩) |
      ⟨bad,hx,hy,rfl⟩
    · exact .inl (.inl ⟨b,a,c,rfl,rfl,rfl,P.left.laws.weights.symm _ _ _ _ w⟩)
    · exact .inl (.inr ⟨b,a,c,rfl,rfl,rfl,P.right.laws.weights.symm _ _ _ _ w⟩)
    · exact .inr ⟨fun d => bad (Or.imp And.symm And.symm d),hy,hx,rfl⟩
  · intro i x y u e
    rcases (P.wt _ _ _ _).mp e with (⟨a,b,c,rfl,rfl,rfl,w⟩ | ⟨a,b,c,rfl,rfl,rfl,w⟩) |
      ⟨_,hx,_,rfl⟩
    · rcases P.left.laws.weights.gap _ _ _ _ w with t|⟨v,t,l⟩
      · exact .inl ((P.th _ _).mpr ⟨_,rfl,t⟩)
      · exact .inr ⟨_,(P.th _ _).mpr ⟨_,rfl,t⟩,P.belowLeft l⟩
    · rcases P.right.laws.weights.gap _ _ _ _ w with t|⟨v,t,l⟩
      · exact .inl (P.thresholdRight t)
      · exact .inr ⟨_,P.thresholdRight t,P.belowRight l⟩
    · obtain ⟨v,t,_⟩ := P.left.laws.order.singleton (i+1) (P.vertLevel _ _ hx)
      exact .inr ⟨_,(P.th _ _).mpr ⟨_,rfl,t⟩,
        P.belowTop (P.left.laws.order.threshold_mem _ _ t)⟩

theorem typing : RowTyping M := by
  intro m nz a u v r
  rcases (P.row _ _ _).mp r with l|d
  · obtain ⟨b,x,y,rfl,rfl,rfl,hr⟩ := l.row
    exact P.leftPiece.typing _ _ _ ((tableSymbol_mem_iff h m).mp
      (P.left.supported _ _ hr)) P.order r
  · obtain ⟨b,x,y,rfl,rfl,rfl,hr⟩ := d.row
    exact P.rightPiece.typing _ _ _ ((tableSymbol_mem_iff k m).mp
      (P.right.supported _ _ hr)) P.order r

end VCSimpler.FO.Auxiliary.Construction.Paste.Read
