module

public import VCSimpler.FO.AuxiliaryPasteRead

/-! # Sorts and the order in the finite extension -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction.Paste.Read
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction
variable {A B M : Type} [lang.Structure A] [lang.Structure B] [lang.Structure M]
  {h k i n : ℕ} {f : A → M} {g : B → M} {top : M} {s : ℕ → M → M → M → Prop}
  (P : Read h k f g top s)

include P

theorem sortCases (r : SortTag) (x : M) (t : InSort r x) :
    (∃ a, x = f a ∧ InSort r a) ∨ (∃ b, x = g b ∧ InSort r b) ∨
      (x = top ∧ r = .order) := by
  cases r with
  | order => exact (P.ord x).mp t |>.imp_right fun e => .inr ⟨e,rfl⟩
  | nodes i => exact (P.nd i x).mp t |>.imp_right Or.inl
  | vertices i => exact (P.vert i x).mp t |>.imp_right Or.inl

theorem apart (r t : SortTag) (ne : r ≠ t) (x : M) (a : InSort r x) (b : InSort t x) :
    False := by
  by_cases hx : x ∈ Set.range f
  · obtain ⟨w,rfl⟩ := hx
    have inv (p : SortTag) (h : InSort p (f w)) : InSort p w :=
      (P.atLeft _ ![w]).mp (by
        rw [show f ∘ ![w] = ![f w] by funext j; fin_cases j; rfl]
        exact h)
    exact P.left.laws.order.disjoint _ _ ne w (inv _ a) (inv _ b)
  rcases P.sortCases r _ a with ⟨w,rfl,_⟩ | ⟨w,rfl,hw⟩ | ⟨rfl,rfl⟩
  · exact hx (Set.mem_range_self _)
  · rcases P.sortCases t _ b with ⟨u,e,_⟩ | ⟨u,e,hu⟩ | ⟨e,_⟩
    · exact hx ⟨u,e.symm⟩
    · obtain rfl := P.gi e
      exact P.right.laws.order.disjoint _ _ ne _ hw hu
    · exact P.notRight ⟨w,e⟩
  · rcases P.sortCases t _ b with ⟨u,e,_⟩ | ⟨u,e,_⟩ | ⟨_,e⟩
    · exact P.notLeft ⟨u,e.symm⟩
    · exact P.notRight ⟨u,e.symm⟩
    · exact ne e.symm

theorem ordLeft {x : A} (hx : InOrder x) : InOrder (f x) :=
  (P.ord _).mpr (.inl ⟨x,rfl,hx⟩)

theorem topOrd : InOrder top := (P.ord _).mpr (.inr rfl)

theorem belowTop {x : A} (hx : InOrder x) : Below (f x) top :=
  (P.lt _ _).mpr (.inr ⟨x,rfl,rfl,hx⟩)

theorem belowLeft {x y : A} (xy : Below x y) : Below (f x) (f y) :=
  (P.lt _ _).mpr (.inl ⟨x,y,rfl,rfl,xy⟩)

theorem maximal (x : M) : ¬ Below top x := by
  intro h
  rcases (P.lt _ _).mp h with ⟨a,_,e,_⟩|⟨a,e,_⟩ <;> exact P.notLeft ⟨a,e.symm⟩

theorem thresholdBound (i) (x : M) (a : Threshold i x) : i ≤ h := by
  obtain ⟨y,_,hy⟩ := (P.th _ _).mp a
  exact P.left.height _ _ hy

theorem order : FiniteOrderLaws h M := by
  have L := P.left.laws.order
  refine ⟨P.apart,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y e
    rcases (P.lt _ _).mp e with ⟨a,b,rfl,rfl,ab⟩ | ⟨a,rfl,rfl,ha⟩
    · exact ⟨P.ordLeft (L.typed _ _ ab).1,P.ordLeft (L.typed _ _ ab).2⟩
    · exact ⟨P.ordLeft ha,P.topOrd⟩
  · intro x e
    rcases (P.lt _ _).mp e with ⟨a,b,rfl,eq,ab⟩ | ⟨a,rfl,eq,_⟩
    · obtain rfl := P.fi eq
      exact L.irrefl _ ab
    · exact P.notLeft ⟨a,eq⟩
  · intro x y z e d
    rcases (P.lt _ _).mp e with ⟨a,b,rfl,rfl,ab⟩ | ⟨a,rfl,rfl,_⟩
    · rcases (P.lt _ _).mp d with ⟨u,v,eq,rfl,uv⟩ | ⟨u,_,rfl,_⟩
      · obtain rfl := P.fi eq
        exact P.belowLeft (L.trans _ _ _ ab uv)
      · exact P.belowTop (L.typed _ _ ab).1
    · exact (P.maximal _ d).elim
  · intro x y hx hy
    rcases (P.ord _).mp hx with ⟨a,rfl,ha⟩|rfl <;>
      rcases (P.ord _).mp hy with ⟨b,rfl,hb⟩|rfl
    · exact (L.linear _ _ ha hb).imp (congrArg f)
        (Or.imp (fun t => P.belowLeft t) (fun t => P.belowLeft t))
    · exact .inr (.inl (P.belowTop ha))
    · exact .inr (.inr (P.belowTop hb))
    · exact .inl rfl
  · intro i x hx
    obtain ⟨a,rfl,ha⟩ := (P.th _ _).mp hx
    exact P.ordLeft (L.threshold_mem _ _ ha)
  · intro i hi
    obtain ⟨a,ha,un⟩ := L.singleton i hi
    refine ⟨f a,(P.th _ _).mpr ⟨a,rfl,ha⟩,?_⟩
    intro y hy
    obtain ⟨b,rfl,hb⟩ := (P.th _ _).mp hy
    exact congrArg _ (un b hb)
  · intro i hi x y hx hy
    obtain ⟨a,rfl,ha⟩ := (P.th _ _).mp hx
    obtain ⟨b,rfl,hb⟩ := (P.th _ _).mp hy
    exact P.belowLeft (L.increasing i hi _ _ ha hb)

theorem nodeData : NodeData h k f g top s :=
  ⟨P.toPasted,P.order,P.nd,P.par,P.sim,P.th,P.lt⟩

theorem vertex (i) (x : M) (hx : Vertex i x) :
    x ∈ Set.range f ∨ i < k ∧ x ∈ Set.range g := by
  rcases (P.vert _ _).mp hx with ⟨a,rfl,_⟩ | ⟨b,rfl,hb⟩
  · exact .inl (Set.mem_range_self _)
  · exact .inr ⟨P.right.vertex _ _ hb,Set.mem_range_self _⟩

theorem vertLevel (i) (x : M) (hx : Vertex i x) : i < h := by
  rcases (P.vert _ _).mp hx with ⟨a,_,ha⟩ | ⟨b,_,hb⟩
  · exact P.left.vertex _ _ ha
  · exact (P.right.vertex _ _ hb).trans_le P.le

theorem retained (x : M) : Retained h x := by
  rcases P.cover x with ⟨a,rfl⟩|⟨b,rfl⟩|rfl
  · rcases P.left.retained a with ha|⟨i,hi,ha⟩|⟨i,hi,ha⟩
    · exact .inl (P.ordLeft ha)
    · exact .inr (.inl ⟨i,hi,(P.nd _ _).mpr (.inl ⟨_,rfl,ha⟩)⟩)
    · exact .inr (.inr ⟨i,hi,(P.vert _ _).mpr (.inl ⟨_,rfl,ha⟩)⟩)
  · rcases P.right.retained b with hb|⟨i,hi,hb⟩|⟨i,hi,hb⟩
    · have hx := P.ofRight SortTag.order.symbol ![b] hb
      rw [show g ∘ ![b] = ![g b] by funext j; fin_cases j; rfl] at hx
      exact .inl hx
    · exact .inr (.inl ⟨i,hi.trans_le P.le,(P.nd _ _).mpr (.inr ⟨_,rfl,hb⟩)⟩)
    · exact .inr (.inr ⟨i,hi.trans_le P.le,(P.vert _ _).mpr (.inr ⟨_,rfl,hb⟩)⟩)
  · exact .inl P.topOrd

end VCSimpler.FO.Auxiliary.Construction.Paste.Read
