module

public import VCSimpler.FO.AuxiliaryRelations

/-! # Inherited parents and similarities in a union of finite diagrams

Closure puts inherited values back in either piece containing the arguments,
within its height. This allows all local node laws to be checked before
specifying any similarity on a mixed pair.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {A B M : Type} [lang.Structure A] [lang.Structure B] {h k i : ℕ}
  {f : A → M} {g : B → M} {top : M} {x y z u v w t p q : M}

namespace NodeGlue

/-- The similarity tuples already present on one side of the span. -/
abbrev Old (f : A → M) (g : B → M) (i : ℕ) :=
  EitherThree f g (similaritySymbol i)

omit [lang.Structure A] [lang.Structure B] in
theorem together_symm (a : Together f g x y) : Together f g y x :=
  a.imp And.symm And.symm

theorem together (a : Old f g i x y u) : Together f g x y := by
  rcases a with ⟨a,b,c,rfl,rfl,rfl,_⟩|⟨a,b,c,rfl,rfl,rfl,_⟩
  · exact .inl ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
  · exact .inr ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩

theorem old_symm (L : Span h k f g top) (a : Old f g i x y u) : Old f g i y x u := by
  rcases a with ⟨a,b,c,rfl,rfl,rfl,s⟩|⟨a,b,c,rfl,rfl,rfl,s⟩
  · exact .inl ⟨_,_,_,rfl,rfl,rfl,L.left.laws.nodes.symm i a b c s⟩
  · exact .inr ⟨_,_,_,rfl,rfl,rfl,L.right.laws.nodes.symm i a b c s⟩

variable [lang.Structure M] {s : ℕ → M → M → M → Prop} (P : NodeData h k f g top s)
include P

private theorem unaryL (r : lang.Relations 1) (a : A) :
    RelMap r ![f a] ↔ RelMap r ![a] := by
  rw [← P.atLeft r ![a] ]
  exact iff_of_eq (congrArg (RelMap r) (by funext j; fin_cases j; rfl))

private theorem unaryR (r : lang.Relations 1) (a : B) (mem : ⟨1,r⟩ ∈ unmarkedSymbols k) :
    RelMap r ![g a] ↔ RelMap r ![a] := by
  rw [← P.atRight r ![a] mem]
  exact iff_of_eq (congrArg (RelMap r) (by funext j; fin_cases j; rfl))

theorem ltL (x y : A) : Below (f x) (f y) ↔ Below x y := by
  unfold Below
  rw [← P.atLeft ltSymbol ![x,y] ]
  exact iff_of_eq (congrArg (RelMap _) (by funext j; fin_cases j <;> rfl))

theorem ltR (x y : B) : Below (g x) (g y) ↔ Below x y := by
  unfold Below
  rw [← P.atRight ltSymbol ![x,y] ((mem_unmarkedSymbols _ _).mpr ⟨Nat.zero_le _,trivial⟩)]
  exact iff_of_eq (congrArg (RelMap _) (by funext j; fin_cases j <;> rfl))

theorem ordL (a : A) : InOrder (f a) ↔ InOrder a := unaryL P _ a

theorem nodeL (i : ℕ) (a : A) : Node i (f a) ↔ Node i a := unaryL P _ a

theorem nodeR (ik : i < k) (b : B) : Node i (g b) ↔ Node i b := by
  refine unaryR P _ _ ?_
  rw [mem_unmarkedSymbols]
  cases i <;> exact ⟨ik,by intro e; cases e⟩

theorem place (hx : Node i x) : x ∈ Set.range f ∨ i < k ∧ x ∈ Set.range g := by
  rcases (P.nd _ _).mp hx with ⟨a,rfl,_⟩|⟨b,rfl,hb⟩
  · exact .inl ⟨a,rfl⟩
  · exact .inr ⟨P.right.node _ _ hb,b,rfl⟩

theorem parent_typed (r : Parent i x p) : Node (i+1) x ∧ Node i p := by
  rw [P.nd,P.nd]
  rcases (P.par _ _ _).mp r with ⟨a,b,rfl,rfl,v⟩|⟨a,b,rfl,rfl,v⟩
  · obtain ⟨ha,hb⟩ := P.left.laws.nodes.parent_typed i a b v
    exact ⟨.inl ⟨_,rfl,ha⟩,.inl ⟨_,rfl,hb⟩⟩
  · obtain ⟨ha,hb⟩ := P.right.laws.nodes.parent_typed i a b v
    exact ⟨.inr ⟨_,rfl,ha⟩,.inr ⟨_,rfl,hb⟩⟩

private theorem parentL {a : A} (r : Parent i (f a) p) :
    ∃ b, p = f b ∧ Parent i a b := by
  have mem : p ∈ Set.range f := by
    rcases (P.par _ _ _).mp r with ⟨_,b,_,rfl,_⟩|⟨x,y,e,rfl,v⟩
    · exact ⟨b,rfl⟩
    have hi := P.right.node _ _ (P.right.laws.nodes.parent_typed i x y v).1
    exact P.closedR.parent i hi x (show g x ∈ Set.range f from ⟨a,e⟩) y v
  obtain ⟨b,rfl⟩ := mem
  refine ⟨b,rfl,(P.atLeft (parentSymbol i) ![a,b]).mp ?_⟩
  rwa [show f ∘ ![a,b] = ![f a,f b] by funext j; fin_cases j <;> rfl]

theorem parent (hx : Node (i+1) x) : ∃! p, Parent i x p := by
  rcases place P hx with ⟨a,rfl⟩ | ⟨ik,b,rfl⟩
  · obtain ⟨p,hp,uniq⟩ := P.left.laws.nodes.parent i a ((nodeL P _ _).mp hx)
    refine ⟨f p,(P.par _ _ _).mpr (.inl ⟨a,p,rfl,rfl,hp⟩),?_⟩
    intro q hq
    obtain ⟨v,rfl,hv⟩ := parentL P hq
    exact congrArg f (uniq _ hv)
  · obtain ⟨p,hp,uniq⟩ := P.right.laws.nodes.parent i b ((nodeR P ik _).mp hx)
    refine ⟨g p,(P.par _ _ _).mpr (.inr ⟨b,p,rfl,rfl,hp⟩),?_⟩
    intro q hq
    have mem : q ∈ Set.range g := by
      rcases (P.par _ _ _).mp hq with ⟨a,v,e,rfl,r⟩|⟨_,v,_,rfl,_⟩
      · exact P.closedL.parent i ik a (show f a ∈ Set.range g from ⟨b,e⟩) v r
      · exact ⟨v,rfl⟩
    obtain ⟨v,rfl⟩ := mem
    apply congrArg g
    apply uniq
    apply (P.atRight (parentSymbol i) ![b,v]
      ((mem_unmarkedSymbols _ _).mpr ⟨ik,by intro e; cases e⟩)).mp
    rwa [show g ∘ ![b,v] = ![g b,g v] by funext j; fin_cases j <;> rfl]

theorem old_typed (a : Old f g i x y u) :
    Node i x ∧ Node i y ∧ x ≠ y ∧ ∃ c, u = f c ∧ InOrder c := by
  rw [P.nd,P.nd]
  rcases a with ⟨a,b,c,rfl,rfl,rfl,r⟩|⟨a,b,c,rfl,rfl,rfl,r⟩
  · obtain ⟨ha,hb,ne,hc⟩ := P.left.laws.nodes.similarity_typed i a b c r
    exact ⟨.inl ⟨_,rfl,ha⟩,.inl ⟨_,rfl,hb⟩,P.fi.ne ne,c,rfl,hc⟩
  · obtain ⟨ha,hb,ne,hc⟩ := P.right.laws.nodes.similarity_typed i a b c r
    obtain ⟨d,eq⟩ := P.orders c hc
    have ord : InOrder (g c) := (unaryR P SortTag.order.symbol c
      ((mem_unmarkedSymbols _ _).mpr ⟨Nat.zero_le _,trivial⟩)).mpr hc
    exact ⟨.inr ⟨_,rfl,ha⟩,.inr ⟨_,rfl,hb⟩,P.gi.ne ne,d,eq.symm,
      (ordL P d).mp (eq.symm ▸ ord)⟩

theorem old_order (a : Old f g i x y u) : InOrder u := by
  obtain ⟨_,_,_,c,rfl,hc⟩ := old_typed P a
  exact (ordL P c).mpr hc

theorem oldL {a b : A} (r : Old f g i (f a) (f b) u) :
    ∃ c, u = f c ∧ Similarity i a b c := by
  obtain ⟨_,_,_,c,rfl,_⟩ := old_typed P r
  refine ⟨c,rfl,(P.atLeft (similaritySymbol i) ![a,b,c]).mp ?_⟩
  rw [show f ∘ ![a,b,c] = ![f a,f b,f c] by funext j; fin_cases j <;> rfl]
  exact (P.sim _ _ _ _).mpr (.inl r)

theorem oldR (ik : i < k) {a b : B} (r : Old f g i (g a) (g b) u) :
    ∃ c, u = g c ∧ Similarity i a b c := by
  have mem : u ∈ Set.range g := by
    rcases r with ⟨x,y,z,hx,hy,rfl,v⟩|⟨_,_,c,_,_,rfl,_⟩
    · exact P.closedL.similarity i ik x (show f x ∈ Set.range g from ⟨a,hx⟩)
        y (show f y ∈ Set.range g from ⟨b,hy⟩) z v
    · exact ⟨c,rfl⟩
  obtain ⟨c,rfl⟩ := mem
  have hm : ⟨3,similaritySymbol i⟩ ∈ unmarkedSymbols k := by
    rw [mem_unmarkedSymbols]
    cases i <;> exact ⟨ik,by intro e; cases e⟩
  refine ⟨c,rfl,(P.atRight (similaritySymbol i) ![a,b,c] hm).mp ?_⟩
  rw [show g ∘ ![a,b,c] = ![g a,g b,g c] by funext j; fin_cases j <;> rfl]
  exact (P.sim _ _ _ _).mpr (.inl r)

private theorem triple (hx : Node i x) (hy : Node i y) (hz : Node i z)
    (xy : Together f g x y) (yz : Together f g y z) (xz : Together f g x z) :
    (x ∈ Set.range f ∧ y ∈ Set.range f ∧ z ∈ Set.range f) ∨
    (i < k ∧ x ∈ Set.range g ∧ y ∈ Set.range g ∧ z ∈ Set.range g) := by
  by_cases a : x ∈ Set.range f
  · by_cases b : y ∈ Set.range f
    · by_cases c : z ∈ Set.range f
      · exact .inl ⟨a,b,c⟩
      exact .inr ⟨((place P hz).resolve_left c).1,
        (xz.resolve_left fun m => c m.2).1,yz.resolve_left fun m => c m.2⟩
    exact .inr ⟨((place P hy).resolve_left b).1,
      (xy.resolve_left fun m => b m.2).1,yz.resolve_left fun m => b m.1⟩
  exact .inr ⟨((place P hx).resolve_left a).1,(xy.resolve_left fun m => a m.1).1,
    (xy.resolve_left fun m => a m.1).2,(xz.resolve_left fun m => a m.1).2⟩

theorem old_exists (hx : Node i x) (hy : Node i y) (ne : x ≠ y) (side : Together f g x y) :
    ∃! u, Old f g i x y u := by
  have xx : Together f g x x := side.imp (fun a => ⟨a.1,a.1⟩) (fun a => ⟨a.1,a.1⟩)
  rcases triple P hx hx hy xx side side with
    ⟨⟨a,rfl⟩,_,⟨b,rfl⟩⟩|⟨ik,⟨a,rfl⟩,_,⟨b,rfl⟩⟩
  · obtain ⟨c,hc,uniq⟩ := P.left.laws.nodes.similarity i a b
      ((nodeL P _ _).mp hx) ((nodeL P _ _).mp hy) (fun e => ne (congrArg f e))
    refine ⟨f c,.inl ⟨a,b,c,rfl,rfl,rfl,hc⟩,?_⟩
    intro v hv
    obtain ⟨d,rfl,hd⟩ := oldL P hv
    exact congrArg f (uniq d hd)
  · obtain ⟨c,hc,uniq⟩ := P.right.laws.nodes.similarity i a b
      ((nodeR P ik _).mp hx) ((nodeR P ik _).mp hy) (fun e => ne (congrArg g e))
    refine ⟨g c,.inr ⟨a,b,c,rfl,rfl,rfl,hc⟩,?_⟩
    intro v hv
    obtain ⟨d,rfl,hd⟩ := oldR P ik hv
    exact congrArg g (uniq d hd)

theorem old_floor (a : Old f g i x y u) (ht : Threshold 0 t) : ¬ Below u t := by
  rcases a with ⟨x,y,c,rfl,rfl,rfl,r⟩|⟨x,y,c,rfl,rfl,rfl,r⟩
  · obtain ⟨d,rfl,hd⟩ := (P.th _ _).mp ht
    exact fun lt => P.left.laws.nodes.floor i x y c d r hd ((ltL P _ _).mp lt)
  · obtain ⟨d,hd,_⟩ := P.right.laws.order.singleton 0 (Nat.zero_le _)
    have zero : Threshold 0 (g d) := (unaryR P (thresholdSymbol 0) d
      ((thresholdSymbol_mem_iff _ _).mpr (Nat.zero_le _))).mpr hd
    obtain rfl := (P.order.singleton 0 (Nat.zero_le _)).unique ht zero
    exact fun lt => P.right.laws.nodes.floor i x y c d r hd ((ltR P _ _).mp lt)

theorem old_ultra (xy : Old f g i x y u) (yz : Old f g i y z v) (xz : Old f g i x z w) :
    ¬ (Below w u ∧ Below w v) := by
  have a := old_typed P xy
  have b := old_typed P yz
  rcases triple P a.1 a.2.1 b.2.1 (together xy) (together yz) (together xz) with
    ⟨⟨l,rfl⟩,⟨m,rfl⟩,⟨r,rfl⟩⟩|⟨ik,⟨l,rfl⟩,⟨m,rfl⟩,⟨r,rfl⟩⟩
  · obtain ⟨_,rfl,s⟩ := oldL P xy
    obtain ⟨_,rfl,t⟩ := oldL P yz
    obtain ⟨_,rfl,d⟩ := oldL P xz
    rw [ltL P,ltL P]
    exact P.left.laws.nodes.ultrametric _ _ _ _ _ _ _ s t d
  · obtain ⟨_,rfl,s⟩ := oldR P ik xy
    obtain ⟨_,rfl,t⟩ := oldR P ik yz
    obtain ⟨_,rfl,d⟩ := oldR P ik xz
    rw [ltR P,ltR P]
    exact P.right.laws.nodes.ultrametric _ _ _ _ _ _ _ s t d

/-- Distinct parents of an inherited pair are still in a common piece,
with similarity at least the similarity of the children. -/
theorem old_parent (xy : Old f g (i+1) x y u) (xp : Parent i x p) (yq : Parent i y q)
    (ne : p ≠ q) : ∃ v, Old f g i p q v ∧ ¬ Below v u := by
  have ux := parent P (parent_typed P xp).1
  have uy := parent P (parent_typed P yq).1
  rcases xy with ⟨a,b,c,rfl,rfl,rfl,r⟩|⟨a,b,c,rfl,rfl,rfl,r⟩
  · have L := P.left.laws.nodes
    obtain ⟨ha,hb,_⟩ := L.similarity_typed (i+1) a b c r
    obtain ⟨d,hd,_⟩ := L.parent _ _ ha
    obtain ⟨e,he,_⟩ := L.parent _ _ hb
    obtain rfl : p = f d := ux.unique xp ((P.par _ _ _).mpr (.inl ⟨_,_,rfl,rfl,hd⟩))
    obtain rfl : q = f e := uy.unique yq ((P.par _ _ _).mpr (.inl ⟨_,_,rfl,rfl,he⟩))
    obtain ⟨v,hv,_⟩ := L.similarity i d e (L.parent_typed _ _ _ hd).2
      (L.parent_typed _ _ _ he).2 (fun eq => ne (congrArg f eq))
    exact ⟨f v,.inl ⟨d,e,v,rfl,rfl,rfl,hv⟩,
      fun lt => L.monotone _ _ _ _ _ _ _ hd he r hv ((ltL P _ _).mp lt)⟩
  · have L := P.right.laws.nodes
    obtain ⟨ha,hb,_⟩ := L.similarity_typed (i+1) a b c r
    obtain ⟨d,hd,_⟩ := L.parent _ _ ha
    obtain ⟨e,he,_⟩ := L.parent _ _ hb
    obtain rfl : p = g d := ux.unique xp ((P.par _ _ _).mpr (.inr ⟨_,_,rfl,rfl,hd⟩))
    obtain rfl : q = g e := uy.unique yq ((P.par _ _ _).mpr (.inr ⟨_,_,rfl,rfl,he⟩))
    obtain ⟨v,hv,_⟩ := L.similarity i d e (L.parent_typed _ _ _ hd).2
      (L.parent_typed _ _ _ he).2 (fun eq => ne (congrArg g eq))
    exact ⟨g v,.inr ⟨d,e,v,rfl,rfl,rfl,hv⟩,
      fun lt => L.monotone _ _ _ _ _ _ _ hd he r hv ((ltR P _ _).mp lt)⟩

end NodeGlue
end VCSimpler.FO.Auxiliary.Construction
