module

public import VCSimpler.FO.AuxiliarySeed

/-! # Inserting a single order point in a finite unmarked structure

Only the order sort and its strict relation acquire tuples. In particular
all high-arity facts, including the rows and transfers, come from the old
structure, even when the new point lies between two named thresholds. -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction.OrderStep

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset UnsignedCode
open UnsignedCode.ForRule (pack tableSymbol)

variable {A : Type} {h k m : ℕ} [lang.Structure A]

abbrev Space (A : Type) := A ⊕ Unit

class Cut (A : Type) [lang.Structure A] where
  low : A → Prop
  down : ∀ x y, Below x y → low y → low x

variable [P : Cut A]

def extra (P : Cut A) : (k : ℕ) → lang.Relations k → (Fin k → Space A) → Prop
  | 1,r,_ => r = SortTag.order.symbol
  | 2,r,v => r = ltSymbol ∧
      ((∃ x, v 0 = .inl x ∧ v 1 = .inr () ∧ InOrder x ∧ P.low x) ∨
       (∃ y, v 0 = .inr () ∧ v 1 = .inl y ∧ InOrder y ∧ ¬ P.low y))
  | _,_,_ => False

@[instance_reducible] def model (P : Cut A) : lang.Structure (Space A) where
  RelMap {k} r v := (∃ a : Fin k → A, v = Sum.inl ∘ a ∧ RelMap r a) ∨
    (∃ j, (v j).isRight = true) ∧ extra P k r v

local instance inst : lang.Structure (Space A) := model P

theorem old (r : lang.Relations k) (a : Fin k → A) :
    RelMap r (Sum.inl ∘ a : Fin k → Space A) ↔ RelMap r a := by
  refine ⟨?_, fun h => .inl ⟨a, rfl, h⟩⟩
  rintro (⟨b,e,h⟩ | ⟨⟨j,hj⟩,_⟩)
  · obtain rfl : a = b := funext fun i => Sum.inl.inj (congrFun e i)
    exact h
  · cases hj

private theorem unary (r : lang.Relations 1) (x : A) :
    RelMap r ![(.inl x : Space A)] ↔ RelMap r ![x] := by
  rw [← old r ![x] ]
  exact iff_of_eq (congrArg (RelMap r) (by funext i; fin_cases i; rfl))

def inclusion : A ↪[lang] Space A where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel' := fun {_} r v => old r v
  map_fun' := fun {_} f => nomatch f

theorem sortOld (s : SortTag) (x : A) :
    InSort s (.inl x : Space A) ↔ InSort s x := unary _ _

theorem sortNew (s : SortTag) :
    InSort s (.inr () : Space A) ↔ s = .order := by
  refine ⟨?_,by rintro rfl; exact .inr ⟨⟨0,rfl⟩,rfl⟩⟩
  rintro (⟨v,e,_⟩|⟨_,e⟩)
  · cases congrFun e 0
  exact Seed.sort_inj e

theorem ordOld (x : A) : InOrder (.inl x : Space A) ↔ InOrder x := sortOld _ _

theorem fresh : InOrder (.inr () : Space A) := (sortNew _).mpr rfl

theorem th (i : ℕ) (x : Space A) :
    Threshold i x ↔ ∃ a, x = .inl a ∧ Threshold i a := by
  cases x with
  | inl a => simp [Threshold, unary]
  | inr u =>
    simp only [Sum.inr_ne_inl, false_and, exists_false, iff_false]
    rintro (⟨v,e,_⟩|⟨_,e⟩)
    · cases congrFun e 0
    exact Seed.sort_ne .order i (Eq.symm e)

private theorem unit_eq (x : Unit) : x = () := rfl

theorem nd (i : ℕ) (x : Space A) : Node i x ↔ ∃ a, x = .inl a ∧ Node i a := by
  rcases x with a|u <;> simp [unit_eq,Node,sortOld,sortNew]

theorem vert (i : ℕ) (x : Space A) : Vertex i x ↔ ∃ a, x = .inl a ∧ Vertex i a := by
  rcases x with a|u <;> simp [unit_eq,Vertex,sortOld,sortNew]

theorem belowOld (a b : A) :
    Below (.inl a : Space A) (.inl b) ↔ Below a b := by
  unfold Below
  rw [← old (P := P) ltSymbol ![a,b] ]
  exact iff_of_eq (congrArg (RelMap _) (by funext i; fin_cases i <;> rfl))

theorem left (a : A) :
    Below (.inl a : Space A) (.inr ()) ↔ InOrder a ∧ P.low a := by
  refine ⟨?_,fun h => .inr ⟨⟨1,rfl⟩,rfl,.inl ⟨_,rfl,rfl,h⟩⟩⟩
  rintro (⟨v,e,_⟩|⟨_,_,⟨x,e,_,h⟩|⟨_,e,_⟩⟩)
  · cases congrFun e 1
  · exact Sum.inl.inj e ▸ h
  · cases e

theorem right (a : A) :
    Below (.inr () : Space A) (.inl a) ↔ InOrder a ∧ ¬ P.low a := by
  refine ⟨?_,fun h => .inr ⟨⟨0,rfl⟩,rfl,.inr ⟨_,rfl,rfl,h⟩⟩⟩
  rintro (⟨v,e,_⟩|⟨_,_,⟨_,e,_⟩|⟨x,_,e,h⟩⟩)
  · cases congrFun e 0
  · cases e
  · exact Sum.inl.inj e ▸ h

theorem self : ¬ Below (.inr () : Space A) (.inr ()) := by
  rintro (⟨v,e,_⟩|⟨_,_,⟨_,e,_⟩|⟨_,_,e,_⟩⟩)
  · cases congrFun e 0
  · cases e
  · cases e

private theorem two (r : lang.Relations 2) (hr : r ≠ ltSymbol) (x y : Space A) :
    RelMap r ![x,y] ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ RelMap r ![a,b] := by
  constructor
  · rintro (⟨a,e,h⟩ | ⟨_,h⟩)
    · exact ⟨a 0,a 1,congrFun e 0,congrFun e 1,
        (show a = ![a 0,a 1] by funext i; fin_cases i <;> rfl) ▸ h⟩
    · exact (hr h.1).elim
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact .inl ⟨![a,b], by funext i; fin_cases i <;> rfl, h⟩

theorem par (i : ℕ) (x y : Space A) :
    Parent i x y ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ Parent i a b :=
  two (parentSymbol i) (by intro e; cases e) x y

theorem sim (i : ℕ) (x y u : Space A) :
    Similarity i x y u ↔ ∃ a b t, x = .inl a ∧ y = .inl b ∧ u = .inl t ∧ Similarity i a b t := by
  constructor
  · rintro (⟨a,e,h⟩ | ⟨_,h⟩)
    · refine ⟨a 0,a 1,a 2,congrFun e 0,congrFun e 1,congrFun e 2,?_⟩
      unfold Similarity
      rwa [show ![a 0,a 1,a 2] = a by funext j; fin_cases j <;> rfl]
    · exact False.elim h
  · rintro ⟨a,b,t,rfl,rfl,rfl,h⟩
    exact .inl ⟨![a,b,t], by funext j; fin_cases j <;> rfl, h⟩

theorem wt (i : ℕ) (x y u : Space A) :
    Weight i x y u ↔ ∃ a b t, x = .inl a ∧ y = .inl b ∧ u = .inl t ∧ Weight i a b t := by
  constructor
  · rintro (⟨a,e,h⟩ | ⟨_,h⟩)
    · refine ⟨a 0,a 1,a 2,congrFun e 0,congrFun e 1,congrFun e 2,?_⟩
      unfold Weight
      rwa [show ![a 0,a 1,a 2] = a by funext j; fin_cases j <;> rfl]
    · exact False.elim h
  · rintro ⟨a,b,t,rfl,rfl,rfl,h⟩
    exact .inl ⟨![a,b,t], by funext j; fin_cases j <;> rfl, h⟩

variable (g : Good h A)

include g in
theorem order : FiniteOrderLaws h (Space A) := by
  have o := g.laws.order
  constructor
  · rintro s t ne (x|⟨⟩) a b
    · exact o.disjoint _ _ ne _ ((sortOld _ _).mp a) ((sortOld _ _).mp b)
    · exact ne (((sortNew _).mp a).trans ((sortNew _).mp b).symm)
  · rintro (x|_) (y|_) l
    · exact ⟨(ordOld _).mpr (o.typed _ _ ((belowOld _ _).mp l)).1,
        (ordOld _).mpr (o.typed _ _ ((belowOld _ _).mp l)).2⟩
    · exact ⟨(ordOld _).mpr ((left _).mp l).1,fresh⟩
    · exact ⟨fresh,(ordOld _).mpr ((right _).mp l).1⟩
    · exact (self l).elim
  · rintro (x|⟨⟩)
    · exact fun l => o.irrefl _ ((belowOld _ _).mp l)
    · exact self
  · rintro (x|⟨⟩) (y|⟨⟩) (z|⟨⟩) <;> simp only [unit_eq,belowOld,left,right,self,false_implies,
      implies_true]
    · exact o.trans _ _ _
    · exact fun l u => ⟨(o.typed _ _ l).1,P.down _ _ l u.2⟩
    · rintro ⟨a,b⟩ ⟨c,d⟩
      rcases o.linear _ _ a c with rfl|l|l
      · exact (d b).elim
      · exact l
      · exact (d (P.down _ _ l b)).elim
    · exact fun u l => ⟨(o.typed _ _ l).2,fun t => u.2 (P.down _ _ l t)⟩
    · exact fun u v => u.2 v.2
  · rintro (x|⟨⟩) (y|⟨⟩) hx hy
    · simpa only [Sum.inl.injEq,belowOld] using
        o.linear x y ((ordOld _).mp hx) ((ordOld _).mp hy)
    · by_cases a : P.low x
      · exact .inr (.inl ((left _).mpr ⟨(ordOld _).mp hx,a⟩))
      · exact .inr (.inr ((right _).mpr ⟨(ordOld _).mp hx,a⟩))
    · by_cases a : P.low y
      · exact .inr (.inr ((left _).mpr ⟨(ordOld _).mp hy,a⟩))
      · exact .inr (.inl ((right _).mpr ⟨(ordOld _).mp hy,a⟩))
    · exact .inl rfl
  · intro i x t
    obtain ⟨a,rfl,ha⟩ := (th _ _).mp t
    exact (ordOld _).mpr (o.threshold_mem _ _ ha)
  · intro i hi
    obtain ⟨x,hx,u⟩ := o.singleton i hi
    simp only [th]
    refine ⟨.inl x, ⟨x,rfl,hx⟩,?_⟩
    rintro _ ⟨y,rfl,hy⟩
    exact congrArg Sum.inl (u _ hy)
  · simp only [th]
    rintro i hi _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact (belowOld _ _).mpr (o.increasing i hi _ _ hx hy)

include g in
theorem nodes : NodeLaws (Space A) := by
  have d := g.laws.nodes
  constructor
  · simp only [par,nd]
    rintro _ _ _ ⟨x,y,rfl,rfl,p⟩
    simpa using d.parent_typed _ _ _ p
  · simp only [nd,par]
    rintro i _ ⟨x,rfl,hx⟩
    obtain ⟨y,p,u⟩ := d.parent _ _ hx
    refine ⟨.inl y,⟨_,_,rfl,rfl,p⟩,?_⟩
    rintro _ ⟨z,w,e,rfl,q⟩
    obtain rfl := Sum.inl.inj e
    exact congrArg Sum.inl (u _ q)
  · simp only [sim,nd]
    rintro _ _ _ _ ⟨x,y,t,rfl,rfl,rfl,s⟩
    simpa [ordOld] using d.similarity_typed _ _ _ _ s
  · simp only [nd,sim]
    rintro i _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩ ne
    obtain ⟨t,s,u⟩ := d.similarity _ _ _ hx hy (fun e => ne (congrArg Sum.inl e))
    refine ⟨.inl t,⟨_,_,_,rfl,rfl,rfl,s⟩,?_⟩
    rintro _ ⟨a,b,c,e,g,rfl,q⟩
    obtain rfl := Sum.inl.inj e
    obtain rfl := Sum.inl.inj g
    exact congrArg Sum.inl (u _ q)
  · simp only [sim]
    rintro _ _ _ _ ⟨x,y,t,rfl,rfl,rfl,s⟩
    exact ⟨_,_,_,rfl,rfl,rfl,d.symm _ _ _ _ s⟩
  · simp only [sim,th]
    rintro _ _ _ _ _ ⟨x,y,t,rfl,rfl,rfl,s⟩ ⟨u,rfl,hu⟩
    simpa [belowOld] using d.floor _ _ _ _ _ s hu
  · simp only [sim]
    rintro _ _ _ _ _ _ _ ⟨x,y,t,rfl,rfl,rfl,s⟩
    simp only [Sum.inl.injEq]
    rintro ⟨_,z,v,rfl,rfl,rfl,q⟩ ⟨_,_,w,rfl,e,rfl,r⟩
    obtain rfl := Sum.inl.inj e
    simpa [belowOld] using d.ultrametric _ _ _ _ _ _ _ s q r
  · simp only [par,sim]
    rintro _ _ _ _ _ _ _ ⟨x,p,rfl,rfl,a⟩ ⟨y,q,rfl,rfl,b⟩
    simp only [Sum.inl.injEq]
    rintro ⟨_,_,u,rfl,rfl,rfl,s⟩ ⟨_,_,v,rfl,rfl,rfl,t⟩
    simpa [belowOld] using d.monotone _ _ _ _ _ _ _ a b s t

private theorem oldWeight (i : ℕ) (a b t : A) :
    Weight i (.inl a : Space A) (.inl b) (.inl t) ↔ Weight i a b t := by
  simp [wt]

include g in
theorem weights : WeightLaws (Space A) := by
  have w := g.laws.weights
  constructor
  · simp only [vert,wt]
    rintro i _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩ ne
    obtain ⟨t,ht⟩ := w.total _ _ _ hx hy (fun e => ne (congrArg Sum.inl e))
    exact ⟨_,_,_,_,rfl,rfl,rfl,ht⟩
  · simp only [wt]
    rintro _ _ _ _ ⟨x,y,t,rfl,rfl,rfl,h⟩
    simpa [vert,ordOld] using w.typed _ _ _ _ h
  · simp only [wt]
    rintro _ _ _ _ ⟨x,y,t,rfl,rfl,rfl,h⟩
    exact ⟨_,_,_,rfl,rfl,rfl,w.symm _ _ _ _ h⟩
  · simp only [wt]
    rintro _ _ _ _ _ ⟨x,y,t,rfl,rfl,rfl,h⟩ ⟨_,_,u,e,f,rfl,q⟩
    cases e; cases f
    exact congrArg Sum.inl (w.unique _ _ _ _ _ h q)
  · simp only [wt,th]
    rintro _ _ _ _ ⟨a,b,t,rfl,rfl,rfl,h⟩
    rcases w.gap _ _ _ _ h with low|⟨a,ha,l⟩
    · exact .inl ⟨_,rfl,low⟩
    · exact .inr ⟨_,⟨_,rfl,ha⟩,(belowOld _ _).mpr l⟩

private theorem noLarge {r : lang.Relations k} {v : Fin k → Space A} (l : 2 < k) :
    ¬ extra P k r v := by
  match k with
  | 0 | 1 | 2 => omega
  | _+3 => exact id

variable [NeZero m]

theorem rowOld (a : Auxiliary.Family m (width m) A) (u v : A) :
    Row m (fun i => Sum.inl ∘ a i : Auxiliary.Family m (width m) (Space A)) (.inl u) (.inl v) ↔
      Row m a u v := by
  unfold Row
  rw [← old (tableSymbol .factorial m) (pack .factorial a u v)]
  apply iff_of_eq
  apply congrArg (RelMap _)
  funext l
  cases l using Fin.addCases with
  | left l => simp [pack, Function.uncurry]
  | right l => fin_cases l <;> simp [pack]

theorem rowInv {a : Auxiliary.Family m (width m) (Space A)} {u v} (h : Row m a u v) :
    (∃ b : Auxiliary.Family m (width m) A, ∃ x y, a = (fun i => Sum.inl ∘ b i) ∧
      u = .inl x ∧ v = .inl y ∧ Row m b x y) := by
  rcases h with ⟨b,e,h⟩ | ⟨_,h⟩
  · refine ⟨fun i j => b (RowTyping.pos m i j), b (RowTyping.out m 0), b (RowTyping.out m 1),
      ?_,?_,?_,?_⟩
    · funext i j
      simpa only [pack,RowTyping.pos,Function.uncurry, Fin.append_left,
        Equiv.symm_apply_apply, Function.comp_apply] using congrFun e (RowTyping.pos m i j)
    · simpa [pack,RowTyping.out] using congrFun e (RowTyping.out m 0)
    · simpa [pack,RowTyping.out] using congrFun e (RowTyping.out m 1)
    · rwa [Row,RowTyping.pack_raw]
  · refine (noLarge ?_ h).elim
    change 2 < m * width m + 2
    have p : 0 < m * width m :=
      Nat.mul_pos (NeZero.pos _) (Nat.mul_pos (NeZero.pos _) (Nat.factorial_pos _))
    omega

include g in
theorem typing : RowTyping (Space A) := by
  intro l nz a u v row
  rcases rowInv row with ⟨b,x,y,rfl,rfl,rfl,r⟩
  · obtain ⟨ve,li,⟨j,hj,kj,t⟩,⟨k,hk,kk,q⟩⟩ := g.laws.typing _ _ _ _ r
    refine ⟨fun p q => (vert _ _).mpr ⟨_,rfl,ve p q⟩, ?_,
      ⟨j,hj,kj,(th _ _).mpr ⟨_,rfl,t⟩⟩, ⟨k,hk,kk,(th _ _).mpr ⟨_,rfl,q⟩⟩⟩
    intro w hw p q f g ne
    obtain ⟨t,rfl,ht⟩ := (th _ _).mp hw
    exact (wt _ _ _ _).mpr (⟨_,_,_,rfl,rfl,rfl,li _ ht p q f g
      (fun e => ne (congrArg Sum.inl e))⟩)

include g in
theorem tables : TableLaws admitted (Space A) := by
  classical
  intro l k nz size x t ht light
  choose u eu hu using fun i => (th _ _).mp (ht i)
  have et : t = Sum.inl ∘ u := funext eu
  subst t
  choose b eb vb using fun i => (vert _ _).mp (light.1 i)
  obtain rfl : x = Sum.inl ∘ b := funext eb
  have li : Light (l-1) b (u 0) :=
    ⟨vb,fun i j ne => (oldWeight _ _ _ _).mp (light.2 i j ne)⟩
  have eq : readTable (Sum.inl ∘ b : Fin k → Space A) (Sum.inl ∘ u) = readTable b u :=
    funext fun a => funext fun i => funext fun j => propext (rowOld _ _ _)
  rw [eq]
  exact g.laws.tables _ _ size _ _ hu li

omit [lang.Structure A] P [NeZero m] in
private theorem packed {α β : Type} (f : α → β) (z : α) (a : Fin (width m) → α)
    (y : Fin (width (m+1)) → α) :
    transferPack m (f z) (f ∘ a) (f ∘ y) = f ∘ transferPack m z a y := by
  funext i
  cases i using Fin.addCases with
  | left i => cases i using Fin.addCases <;> simp [transferPack]
  | right i => simp [transferPack]

omit [lang.Structure A] P [NeZero m] in
private theorem unpack {α : Type} {z w : α} {a b : Fin (width m) → α}
    {y r : Fin (width (m+1)) → α}
    (e : transferPack m z a y = transferPack m w b r) : z = w ∧ a = b ∧ y = r := by
  refine ⟨?_, funext fun i => ?_, funext fun i => ?_⟩
  · simpa [transferPack] using congrFun e (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))
  · simpa [transferPack] using congrFun e (Fin.castAdd _ (Fin.natAdd 1 i))
  · simpa [transferPack] using congrFun e (Fin.natAdd _ i)

theorem transferOld (w : A) (b : Fin (width m) → A) (r : Fin (width (m+1)) → A) :
    transfer m (.inl w : Space A) (Sum.inl ∘ b) (Sum.inl ∘ r) ↔ transfer m w b r := by
  unfold transfer
  rw [packed, old]

theorem transferInv {z : Space A} {a y} (tr : transfer m z a y) :
    (∃ w b r, z = .inl w ∧ a = Sum.inl ∘ b ∧ y = Sum.inl ∘ r ∧ transfer m w b r) := by
  rcases tr with ⟨v,e,h⟩|⟨_,h⟩
  · obtain ⟨w,b,r,rfl⟩ := exists_transferPack m v
    rw [← packed] at e
    obtain ⟨ex,ea,ey⟩ := unpack e
    exact ⟨w,b,r,ex,ea,ey,h⟩
  · refine (noLarge ?_ h).elim
    have p : 0 < width m := Nat.mul_pos (NeZero.pos _) (Nat.factorial_pos _)
    have q : 0 < width (m+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
    omega

theorem definedInv {z : Space A} {a y} (tr : DefinedTransfer m z a y) :
    ∃ w b r, z = .inl w ∧ a = Sum.inl ∘ b ∧ y = Sum.inl ∘ r ∧ DefinedTransfer m w b r := by
  rcases transferInv tr.1 with ⟨w,b,r,rfl,rfl,rfl,h⟩
  · refine ⟨w,b,r,rfl,rfl,rfl,h,?_⟩
    rintro rfl
    exact tr.2 rfl

private theorem listed {a : Fin (width m) → A} {t : A} (s : MapClause.Listed m a t) :
    MapClause.Listed m (Sum.inl ∘ a : Fin (width m) → Space A) (.inl t) :=
  ⟨(rowOld (fun _ => a) _ _).mpr s.1,
    fun i => (vert _ _).mpr ⟨_,rfl,s.2.1 i⟩, Sum.inl_injective.comp s.2.2⟩

omit [lang.Structure A] P in
private theorem comp_inj {α β γ : Type} {a b : α → β}
    (e : (Sum.inl ∘ a : α → β ⊕ γ) = Sum.inl ∘ b) : a = b :=
  funext fun i => Sum.inl.inj (congrFun e i)

theorem maps (L : MapLaws m A) : MapLaws m (Space A) := by
  constructor
  · intro x a y s
    rcases transferInv s with ⟨w,b,r,rfl,rfl,rfl,tr⟩
    · obtain ⟨t,hw,ht,hb,out⟩ := L.typed _ _ _ tr
      refine ⟨.inl t,(nd _ _).mpr ⟨_,rfl,hw⟩,(th _ _).mpr ⟨_,rfl,ht⟩,listed hb,?_⟩
      rcases out with rfl|hy
      · exact .inl rfl
      · exact .inr (listed hy)
  · intro x a y s σ τ
    rcases transferInv s with ⟨w,b,r,rfl,rfl,rfl,tr⟩
    · exact (transferOld w (b ∘ σ) (r ∘ τ)).mpr (L.perm _ _ _ tr σ τ)
  · intro x a y y' s t
    rcases transferInv s with ⟨w,b,r,rfl,rfl,rfl,tr⟩
    · rcases transferInv t with ⟨w',b',r',ex,ea,rfl,tr'⟩
      · cases ex
        obtain rfl := comp_inj ea
        obtain ⟨τ,rfl⟩ := L.unique _ _ _ _ tr tr'
        exact ⟨τ,rfl⟩
  · rintro x a t ⟨hx,ht,ha⟩
    obtain ⟨w,rfl,hw⟩ := (nd _ _).mp hx
    rcases rowInv ha with ⟨b,u,v,ea,rfl,ev,r⟩
    · cases ev
      have eq : a = Sum.inl ∘ b 0 := congrFun ea 0
      have eb : b = fun _ => b 0 := funext fun i => comp_inj ((congrFun ea i).symm.trans eq)
      rw [eb] at r
      subst a
      have hu : Threshold 1 u := (unary _ _).mp ht
      obtain ⟨y,hy⟩ := L.total w (b 0) u ⟨hw,hu,r⟩
      exact ⟨_,(transferOld _ _ _).mpr hy⟩

private theorem setWeight_inv {l : ℕ} {a b : Fin l → A} {u : Space A}
    (s : SetWeight k (Set.range (Sum.inl ∘ a) ∪ Set.range (Sum.inl ∘ b)) u) :
    ∃ x, u = .inl x ∧ SetWeight k (Set.range a ∪ Set.range b) x := by
  let S := Set.range a ∪ Set.range b
  let T : Set (Space A) := Set.range (Sum.inl ∘ a) ∪ Set.range (Sum.inl ∘ b)
  have mem (x : A) : (.inl x : Space A) ∈ T ↔ x ∈ S := by
    simp [T,S,Set.mem_range]
  have up (x : A) (hx : x ∈ weightValues k S) :
      (.inl x : Space A) ∈ weightValues k T := by
    rcases hx with t|⟨y,hy,z,hz,w⟩
    · exact .inl ((th _ _).mpr ⟨x,rfl,t⟩)
    · exact .inr ⟨_,(mem _).mpr hy,_,(mem _).mpr hz,(oldWeight _ _ _ _).mpr w⟩
  have down : ∃ x, u = .inl x ∧ x ∈ weightValues k S := by
    rcases s.1 with t|⟨y,hy,z,hz,w⟩
    · obtain ⟨x,rfl,tx⟩ := (th _ _).mp t
      exact ⟨x,rfl,.inl tx⟩
    · rcases (wt _ _ _ _).mp w with ⟨y',z',x,rfl,rfl,rfl,w'⟩
      · exact ⟨x,rfl,.inr ⟨_,(mem _).mp hy,_,(mem _).mp hz,w'⟩⟩
  obtain ⟨x,rfl,hx⟩ := down
  exact ⟨x,rfl,hx,fun y hy l => s.2 _ (up y hy) ((belowOld _ _).mpr l)⟩

theorem mapWeights (L : MapWeightLaws m A) : MapWeightLaws m (Space A) := by
  intro z a b y r f g u v hu hv
  obtain ⟨x,a',y',rfl,rfl,rfl,f'⟩ := definedInv f
  obtain ⟨w,b',r',e,rfl,rfl,g'⟩ := definedInv g
  cases e
  obtain ⟨s,rfl,hs⟩ := setWeight_inv hu
  obtain ⟨t,rfl,ht⟩ := setWeight_inv hv
  exact fun l => L _ _ _ _ _ f' g' s t hs ht ((belowOld _ _).mp l)

private theorem row_out {a : Auxiliary.Family m (width m) A} {u v : Space A}
    (r : Row m (fun i => Sum.inl ∘ a i) u v) : ∃ x y, u = .inl x ∧ v = .inl y := by
  rcases rowInv r with ⟨_,x,y,_,ex,ey,_⟩
  · exact ⟨x,y,ex,ey⟩

theorem blocks (L : MapBlockLaws m A) : MapBlockLaws m (Space A) := by
  intro z t s a y hs ht f light
  obtain ⟨s',rfl,hs'⟩ := (th _ _).mp hs
  obtain ⟨t',rfl,ht'⟩ := (th _ _).mp ht
  choose w b r ew eb er tr using fun i => definedInv (f i)
  have eq : z = .inl (w 0) := ew 0
  have tr' (i) : DefinedTransfer m (w 0) (b i) (r i) := by
    rw [Sum.inl.inj (eq.symm.trans (ew i))]
    exact tr i
  have ea : a = fun i => Sum.inl ∘ b i := funext eb
  have ey : y = fun i => Sum.inl ∘ r i := funext er
  subst a y z
  obtain ⟨⟨src,dst,inj⟩,rows⟩ := L _ _ _ _ _ hs' ht' tr' (fun i j ne =>
    (oldWeight _ _ _ _).mp (light i j fun e => ne (Sum.inl.inj e)))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨q,hq⟩ := src p ((rowOld (fun _ => Auxiliary.Family.select b p) _ _).mp hp)
    exact ⟨q,(transferOld _ _ _).mpr hq⟩
  · intro q hq
    obtain ⟨p,hp⟩ := dst q ((rowOld (fun _ => Auxiliary.Family.select r q) _ _).mp hq)
    exact ⟨p,(transferOld _ _ _).mpr hp⟩
  · intro i e
    simp only [Set.range_comp,Sum.inl_injective.image_injective.eq_iff] at e ⊢
    exact inj i e
  · intro u v
    constructor
    · intro hu
      obtain ⟨x,y,rfl,rfl⟩ := row_out (a := b) hu
      exact (rowOld (Auxiliary.Family.pad r) _ _).mpr ((rows x y).mp ((rowOld b _ _).mp hu))
    · intro hu
      obtain ⟨x,y,rfl,rfl⟩ := row_out (a := Auxiliary.Family.pad r) hu
      exact (rowOld b _ _).mpr ((rows x y).mpr ((rowOld (Auxiliary.Family.pad r) _ _).mp hu))

include g in
theorem good : Good h (Space A) := by
  refine ⟨⟨order g,nodes g,weights g,typing g,tables g,
    fun i _ hi => maps (g.laws.maps i hi),
    fun i _ hi => mapWeights (g.laws.mapWeights i hi),
    fun i _ hi => blocks (g.laws.blocks i hi)⟩,?_,?_⟩
  · rintro (x|_)
    · rcases g.retained x with a|⟨i,l,t⟩|⟨i,l,t⟩
      · exact .inl ((ordOld _).mpr a)
      · exact .inr (.inl ⟨i,l,(nd _ _).mpr ⟨_,rfl,t⟩⟩)
      · exact .inr (.inr ⟨i,l,(vert _ _).mpr ⟨_,rfl,t⟩⟩)
    · exact .inl fresh
  · rintro k r v (⟨a,_,p⟩ | ⟨_,p⟩)
    · exact g.supported r a p
    rw [mem_unmarkedSymbols]
    match k with
    | 0 | _+3 => exact False.elim p
    | 1 =>
      change r = SortTag.order.symbol at p
      subst r
      exact ⟨Nat.zero_le _,trivial⟩
    | 2 =>
      obtain ⟨rfl,_⟩ := p
      exact ⟨Nat.zero_le _,trivial⟩

theorem steps : OrderSteps where
  between := by
    intro h A f s g x y l
    let : Cut A := ⟨fun a => Below a y,fun a b p q => g.laws.order.trans a b y p q⟩
    obtain ⟨hx,hy⟩ := g.laws.order.typed _ _ l
    exact ⟨Space A,inferInstance,inst,good g,inclusion,.inr (),
      (left x).mpr ⟨hx,l⟩,(right y).mpr ⟨hy,g.laws.order.irrefl y⟩⟩
  lower := by
    intro h A f s g x hx
    let : Cut A := ⟨fun _ => False,fun _ _ _ a => a⟩
    exact ⟨Space A,inferInstance,inst,good g,inclusion,.inr (),(right x).mpr ⟨hx,id⟩⟩
  upper := by
    intro h A f s g x hx
    let : Cut A := ⟨fun _ => True,fun _ _ _ _ => trivial⟩
    exact ⟨Space A,inferInstance,inst,good g,inclusion,.inr (),(left x).mpr ⟨hx,trivial⟩⟩

end VCSimpler.FO.Auxiliary.Construction.OrderStep
