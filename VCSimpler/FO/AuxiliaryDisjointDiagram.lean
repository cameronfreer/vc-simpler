module

public import VCSimpler.FO.AuxiliaryDisjointBlock
public import VCSimpler.FO.AuxiliaryConstruction
public import VCSimpler.FO.AuxiliaryManyPoints
public import VCSimpler.FO.AuxiliaryPreimages
public import VCSimpler.FO.AuxiliaryStable

/-! # Adjoining a disjoint light block

A single fresh component carries the rows of an arbitrary admitted
block. All its cross-weights are high, and the old selectors send
each new edge to the undefined tuple.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.DisjointBlock

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset UnsignedCode
open UnsignedCode.ForRule (pack tableSymbol)
open Preimages (start Tag tag)
open TableCode (mask)

variable {A : Type} {n k m d : ℕ} {D : Data (Fin d)} {C : Copy n D}

abbrev Space (A : Type) (C : Copy n D) := A ⊕ Fin C.m

def edge (C : Copy n D) (i : Fin d) (j : Fin (width n)) : Space A C :=
  .inr ((C.s i).orderEmbOfFin (C.valid.card i) j)

theorem edge_inj (i : Fin d) : Function.Injective (edge C i : Fin (width n) → Space A C) :=
  Sum.inr_injective.comp (Finset.orderEmbOfFin _ _).injective

theorem edge_image (i : Fin d) [DecidableEq A] :
    univ.image (edge C i : Fin (width n) → Space A C) = (C.s i).image Sum.inr := by
  have e := map_orderEmbOfFin_univ (C.s i) (C.valid.card i)
  rw [map_eq_image] at e
  exact (image_image (s := univ) (f := ((C.s i).orderEmbOfFin (C.valid.card i)).toEmbedding)
    (g := (Sum.inr : Fin C.m → Space A C))).symm.trans (congrArg (image Sum.inr) e)

def Source (C : Copy n D) (a : Fin k → Space A C) (i : Fin d) :=
  Set.range a = Set.range (edge C i : Fin (width n) → Space A C)

theorem coord {a : Fin k → Space A C} {i} (s : Source C a i) (j : Fin k) :
    ∃ r, a j = edge C i r := by
  obtain ⟨r,h⟩ := s.le (Set.mem_range_self j)
  exact ⟨r,h.symm⟩

/-- A finite base at any height containing level n. Its order already
contains a weight for pairs crossing to the new block. -/
class Base (A : Type) [lang.Structure A] (n : ℕ) [NeZero n] where
  height : ℕ
  level : n ≤ height
  laws : FiniteLaws height A MapBlockLaws
  lo : A
  one : A
  high : A
  zero : Threshold 0 lo
  first : Threshold 1 one
  lt : Below lo high
  gap : ∃ t, Threshold n t ∧ Below t high

private theorem increasing {A : Type} [lang.Structure A] {h : ℕ}
    (o : FiniteOrderLaws h A) (a b : ℕ) (hb : b ≤ h) (lt : a < b) (x y : A)
    (hx : Threshold a x) (hy : Threshold b y) : Below x y := by
  induction b, lt using Nat.le_induction generalizing y with
  | base => exact o.increasing a hb x y hx hy
  | succ b le ih =>
    obtain ⟨t,ht,_⟩ := o.singleton b (by omega)
    exact o.trans _ _ _ (ih (by omega) _ ht) (o.increasing _ hb _ _ ht hy)

namespace Base

variable [lang.Structure A] [NeZero n] {h : ℕ}

/-- Use any specified high value from the finite order. -/
@[instance_reducible] noncomputable def of_high (L : FiniteLaws h A MapBlockLaws) (hn : n ≤ h)
    (v : A) (high : ∃ t, Threshold n t ∧ Below t v) : Base A n where
  height := h
  level := hn
  laws := L
  lo := (L.order.singleton 0 (Nat.zero_le h)).choose
  one := (L.order.singleton 1 ((NeZero.pos n).trans_le hn)).choose
  high := v
  zero := (L.order.singleton 0 (Nat.zero_le h)).choose_spec.1
  first := (L.order.singleton 1 ((NeZero.pos n).trans_le hn)).choose_spec.1
  lt := by
    obtain ⟨t,ht,lt⟩ := high
    exact L.order.trans _ _ _ (increasing L.order 0 n hn (NeZero.pos n) _ _
      (L.order.singleton 0 (Nat.zero_le h)).choose_spec.1 ht) lt
  gap := high

/-- Below the top level the next threshold always suffices. -/
@[instance_reducible] noncomputable def of_lt (L : FiniteLaws h A MapBlockLaws)
    (hn : n < h) : Base A n :=
  of_high L hn.le (L.order.singleton (n+1) hn).choose (by
    obtain ⟨t,ht,_⟩ := L.order.singleton n hn.le
    exact ⟨t,ht,L.order.increasing _ hn _ _ ht (L.order.singleton (n+1) hn).choose_spec.1⟩)

end Base

variable [lang.Structure A] [NeZero n] [P : Base A n]

def eligible : Space A C → Prop
  | .inl a => Vertex (n-1) a
  | .inr _ => True

def freshPair (x y : Space A C) : Prop :=
  eligible x ∧ eligible y ∧ x ≠ y ∧ (x.isRight = true ∨ y.isRight = true)

def value (P : Base A n) : Space A C → Space A C → A
  | .inr _, .inr _ => P.lo
  | _, _ => P.high

def extra (P : Base A n) (v : Fin k → Space A C) : Tag → Prop
  | .vert m => m = n-1 ∧ ∃ i, HEq v ![(.inr i : Space A C)]
  | .wt m => m = n-1 ∧ ∃ x y : Space A C, freshPair x y ∧
      HEq v ![x,y,.inl (value P x y)]
  | .tab m => m = n ∧ ∃ (a : Family n (width n) (Space A C)) (b : Fin n → Fin d) (u w : A),
      (∀ j, Source C (a j) (b j)) ∧ Threshold (D.grade (mask b)) u ∧
        Threshold (D.row (mask b) (b 0)) w ∧ HEq v (pack .factorial a (.inl u) (.inl w))
  | .tr m => m = n ∧ ∃ (z : A) (a : Fin (width n) → Space A C) (i : Fin d),
      Node n z ∧ Source C a i ∧ HEq v (transferPack n (.inl z) a (fun _ => .inl z))
  | .other => False

@[instance_reducible] def model (P : Base A n) (C : Copy n D) : lang.Structure (Space A C) where
  RelMap {k} r v := (∃ a : Fin k → A, v = Sum.inl ∘ a ∧ RelMap r a) ∨
    (∃ j, (v j).isRight = true) ∧ extra P v (tag r.val)

local instance inst : lang.Structure (Space A C) := model P C

theorem old (r : lang.Relations k) (a : Fin k → A) :
    RelMap r (Sum.inl ∘ a : Fin k → Space A C) ↔ RelMap r a := by
  refine ⟨?_, fun h => .inl ⟨a, rfl, h⟩⟩
  rintro (⟨b,e,h⟩ | ⟨⟨j,hj⟩,_⟩)
  · obtain rfl : a = b := funext fun i => Sum.inl.inj (congrFun e i)
    exact h
  · cases hj

private theorem unary (r : lang.Relations 1) (x : A) :
    RelMap r ![(.inl x : Space A C)] ↔ RelMap r ![x] := by
  rw [← old (C := C) (n := n) r ![x] ]
  exact iff_of_eq (congrArg (RelMap r) (by funext i; fin_cases i; rfl))

private theorem plain (r : lang.Relations 1) (hr : tag r.val = .other) (x : Space A C) :
    RelMap r ![x] ↔ ∃ a, x = .inl a ∧ RelMap r ![a] := by
  cases x with
  | inl a => simp [unary]
  | inr b =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro (⟨a,e,_⟩ | ⟨_,h⟩)
    · cases congrFun e 0
    · rw [hr] at h
      exact h

theorem ord (x : Space A C) : InOrder x ↔ ∃ a, x = .inl a ∧ InOrder a :=
  plain _ rfl x

theorem th (i : ℕ) (x : Space A C) :
    Threshold i x ↔ ∃ a, x = .inl a ∧ Threshold i a :=
  plain (thresholdSymbol i) (by match i with | 0 | 1 | _+2 => rfl) x

theorem nd (i : ℕ) (x : Space A C) :
    Node i x ↔ ∃ a, x = .inl a ∧ Node i a :=
  plain (SortTag.nodes i).symbol (by cases i <;> rfl) x

theorem vert (m : ℕ) (x : Space A C) :
    Vertex m x ↔ (∃ a, x = .inl a ∧ Vertex m a) ∨
      m = n-1 ∧ ∃ i, x = .inr i := by
  cases x with
  | inl a => simp [Vertex, InSort, unary]
  | inr b =>
    have ht : tag (SortTag.vertices m).symbol.val = .vert m := by cases m <;> rfl
    constructor
    · rintro (⟨a,e,_⟩ | ⟨_,h⟩)
      · cases congrFun e 0
      rw [ht] at h
      obtain ⟨eq,i,e⟩ := h
      exact .inr ⟨eq,i,congrFun (eq_of_heq e) 0⟩
    · rintro (⟨a,e,_⟩ | ⟨eq,i,e⟩)
      · cases e
      refine .inr ⟨⟨0,rfl⟩,?_⟩
      rw [ht]
      exact ⟨eq,i,by rw [e]⟩

private theorem two (r : lang.Relations 2) (hr : tag r.val = .other) (x y : Space A C) :
    RelMap r ![x,y] ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ RelMap r ![a,b] := by
  constructor
  · rintro (⟨a,e,h⟩ | ⟨_,h⟩)
    · exact ⟨a 0,a 1,congrFun e 0,congrFun e 1,
        (show a = ![a 0,a 1] by funext i; fin_cases i <;> rfl) ▸ h⟩
    · rw [hr] at h; exact False.elim h
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact .inl ⟨![a,b], by funext i; fin_cases i <;> rfl, h⟩

theorem lt (x y : Space A C) :
    Below x y ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ Below a b := two ltSymbol rfl x y

theorem par (i : ℕ) (x y : Space A C) :
    Parent i x y ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ Parent i a b :=
  two (parentSymbol i) rfl x y

theorem sim (i : ℕ) (x y u : Space A C) :
    Similarity i x y u ↔ ∃ a b t, x = .inl a ∧ y = .inl b ∧ u = .inl t ∧ Similarity i a b t := by
  constructor
  · rintro (⟨a,e,h⟩ | ⟨_,h⟩)
    · refine ⟨a 0,a 1,a 2,congrFun e 0,congrFun e 1,congrFun e 2,?_⟩
      unfold Similarity
      rwa [show ![a 0,a 1,a 2] = a by funext j; fin_cases j <;> rfl]
    · rw [show tag (similaritySymbol i).val = .other by cases i <;> rfl] at h
      exact False.elim h
  · rintro ⟨a,b,t,rfl,rfl,rfl,h⟩
    exact .inl ⟨![a,b,t], by funext j; fin_cases j <;> rfl, h⟩

theorem wt (i : ℕ) (x y u : Space A C) :
    Weight i x y u ↔ (∃ a b t, x = .inl a ∧ y = .inl b ∧ u = .inl t ∧ Weight i a b t) ∨
      i = n-1 ∧ freshPair x y ∧ u = .inl (value P x y) := by
  have ht : tag (weightSymbol i).val = .wt i := by cases i <;> rfl
  constructor
  · rintro (⟨a,e,h⟩ | ⟨_,h⟩)
    · refine .inl ⟨a 0,a 1,a 2,congrFun e 0,congrFun e 1,congrFun e 2,?_⟩
      unfold Weight
      rwa [show ![a 0,a 1,a 2] = a by funext j; fin_cases j <;> rfl]
    · rw [ht] at h
      obtain ⟨e,a,b,hp,eq⟩ := h
      have g := eq_of_heq eq
      obtain rfl : x = a := congrFun g 0
      obtain rfl : y = b := congrFun g 1
      exact .inr ⟨e,hp,congrFun g 2⟩
  · rintro (⟨a,b,t,rfl,rfl,rfl,h⟩ | ⟨e,hp,rfl⟩)
    · exact .inl ⟨![a,b,t], by funext j; fin_cases j <;> rfl, h⟩
    · refine .inr ⟨hp.2.2.2.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩),?_⟩
      rw [ht]
      exact ⟨e,x,y,hp,HEq.rfl⟩

theorem sortOld (s : SortTag) (x : A) :
    InSort s (.inl x : Space A C) ↔ InSort s x := unary _ _

theorem sortNew (s : SortTag) (x : Fin C.m) :
    InSort s (.inr x : Space A C) → s = .vertices (n-1) := by
  cases s with
  | order => simp [← show InOrder (.inr x : Space A C) = InSort .order (.inr x) from rfl, ord]
  | nodes i => exact fun h => by obtain ⟨_,e,_⟩ := (nd i _).mp h; cases e
  | vertices i =>
    intro h
    rcases (vert i _).mp h with ⟨_,e,_⟩ | ⟨e,_⟩
    · cases e
    · rw [e]

theorem order : FiniteOrderLaws P.height (Space A C) := by
  have o := P.laws.order
  constructor
  · rintro s t ne (x|x) a b
    · exact o.disjoint _ _ ne _ ((sortOld _ _).mp a) ((sortOld _ _).mp b)
    · exact ne ((sortNew _ _ a).trans (sortNew _ _ b).symm)
  · simp only [lt,ord]
    rintro _ _ ⟨x,y,rfl,rfl,l⟩
    exact ⟨⟨_,rfl,(o.typed _ _ l).1⟩,_,rfl,(o.typed _ _ l).2⟩
  · simp [lt,o.irrefl]
  · simp only [lt]
    rintro _ _ _ ⟨x,y,rfl,rfl,l⟩ ⟨z,w,e,rfl,q⟩
    obtain rfl := Sum.inl.inj e
    exact ⟨_,_,rfl,rfl,o.trans _ _ _ l q⟩
  · simp only [ord,lt]
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    simpa using o.linear x y hx hy
  · simp only [th,ord]
    rintro _ _ ⟨x,rfl,hx⟩
    exact ⟨_,rfl,o.threshold_mem _ _ hx⟩
  · intro i hi
    obtain ⟨x,hx,u⟩ := o.singleton i hi
    simp only [th]
    refine ⟨.inl x, ⟨x,rfl,hx⟩,?_⟩
    rintro _ ⟨y,rfl,hy⟩
    exact congrArg Sum.inl (u _ hy)
  · simp only [th,lt]
    rintro i hi _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact ⟨_,_,rfl,rfl,o.increasing i hi _ _ hx hy⟩

theorem nodes : NodeLaws (Space A C) := by
  have d := P.laws.nodes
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
  · simp only [sim,nd,ord]
    rintro _ _ _ _ ⟨x,y,t,rfl,rfl,rfl,s⟩
    simpa using d.similarity_typed _ _ _ _ s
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
    simpa [lt] using d.floor _ _ _ _ _ s hu
  · simp only [sim]
    rintro _ _ _ _ _ _ _ ⟨x,y,t,rfl,rfl,rfl,s⟩
    simp only [Sum.inl.injEq]
    rintro ⟨_,z,v,rfl,rfl,rfl,q⟩ ⟨_,_,w,rfl,e,rfl,r⟩
    obtain rfl := Sum.inl.inj e
    simpa [lt] using d.ultrametric _ _ _ _ _ _ _ s q r
  · simp only [par,sim]
    rintro _ _ _ _ _ _ _ ⟨x,p,rfl,rfl,a⟩ ⟨y,q,rfl,rfl,b⟩
    simp only [Sum.inl.injEq]
    rintro ⟨_,_,u,rfl,rfl,rfl,s⟩ ⟨_,_,v,rfl,rfl,rfl,t⟩
    simpa [lt] using d.monotone _ _ _ _ _ _ _ a b s t

private theorem oldWeight (i : ℕ) (a b t : A) :
    Weight i (.inl a : Space A C) (.inl b) (.inl t) ↔ Weight i a b t := by
  simp [wt,freshPair]

private theorem rightVert (p : Fin C.m) : Vertex (n-1) (.inr p : Space A C) :=
  (vert _ _).mpr (.inr ⟨rfl,p,rfl⟩)

private theorem ofEligible (x : Space A C) (h : eligible x) : Vertex (n-1) x := by
  cases x with
  | inl a => exact (vert _ _).mpr (.inl ⟨_,rfl,h⟩)
  | inr p => exact rightVert p

private theorem value_cases (x y : Space A C) : value P x y = P.lo ∨ value P x y = P.high := by
  classical
  cases x <;> cases y <;> simp [value]

theorem weights : WeightLaws (Space A C) := by
  classical
  have w := P.laws.weights
  have o := P.laws.order
  have hi := o.typed _ _ P.lt
  constructor
  · simp only [vert,wt]
    rintro i _ _ (⟨x,rfl,hx⟩|⟨e,j,rfl⟩) (⟨y,rfl,hy⟩|⟨g,k,rfl⟩) ne
    · obtain ⟨t,ht⟩ := w.total _ _ _ hx hy (fun e => ne (congrArg Sum.inl e))
      exact ⟨_,.inl ⟨_,_,_,rfl,rfl,rfl,ht⟩⟩
    · subst i
      exact ⟨_,.inr ⟨rfl,⟨hx,trivial,ne,.inr rfl⟩,rfl⟩⟩
    · subst i
      exact ⟨_,.inr ⟨rfl,⟨trivial,hy,ne,.inl rfl⟩,rfl⟩⟩
    · exact ⟨_,.inr ⟨e,⟨trivial,trivial,ne,.inl rfl⟩,rfl⟩⟩
  · intro i x y u hx
    rcases (wt _ _ _ _).mp hx with ⟨a,b,t,rfl,rfl,rfl,h⟩|⟨rfl,p,rfl⟩
    · simpa [vert,ord] using w.typed _ _ _ _ h
    · refine ⟨ofEligible _ p.1,ofEligible _ p.2.1,p.2.2.1,(ord _).mpr ⟨_,rfl,?_⟩⟩
      rcases value_cases (P := P) x y with e|e
      · exact e.symm ▸ hi.1
      · exact e.symm ▸ hi.2
  · simp only [wt]
    rintro i x y u (⟨a,b,t,rfl,rfl,rfl,h⟩|⟨rfl,p,rfl⟩)
    · exact .inl ⟨_,_,_,rfl,rfl,rfl,w.symm _ _ _ _ h⟩
    · refine .inr ⟨rfl,⟨p.2.1,p.1,Ne.symm p.2.2.1,p.2.2.2.symm⟩,?_⟩
      cases x <;> cases y <;> simp [value]
  · simp only [wt]
    rintro i x y u v (⟨a,b,t,rfl,rfl,rfl,h⟩|⟨rfl,p,rfl⟩)
    · rintro (⟨_,_,t',e,g,rfl,h'⟩ | ⟨_,q,_⟩)
      · cases e; cases g
        exact congrArg Sum.inl (w.unique _ _ _ _ _ h h')
      · simpa using q.2.2.2
    · rintro (⟨_,_,_,rfl,rfl,_,_⟩ | ⟨_,_,rfl⟩)
      · simpa using p.2.2.2
      · rfl
  · simp only [wt,th,lt]
    rintro i x y u (⟨a,b,t,rfl,rfl,rfl,h⟩|⟨rfl,_,rfl⟩)
    · rcases w.gap _ _ _ _ h with low|⟨a,ha,l⟩
      · exact .inl ⟨_,rfl,low⟩
      · exact .inr ⟨_,⟨_,rfl,ha⟩,_,_,rfl,rfl,l⟩
    · rw [Nat.sub_add_cancel (NeZero.pos n)]
      rcases value_cases (P := P) x y with e|e
      · exact .inl ⟨_,congrArg Sum.inl e,P.zero⟩
      · obtain ⟨a,ha,l⟩ := P.gap
        exact .inr ⟨_,⟨_,rfl,ha⟩,_,_,rfl,congrArg Sum.inl e,l⟩

variable [NeZero m]

theorem rowOld (a : Family m (width m) A) (u v : A) :
    Row m (fun i => Sum.inl ∘ a i : Family m (width m) (Space A C)) (.inl u) (.inl v) ↔
      Row m a u v := by
  unfold Row
  rw [← old (C := C) (n := n) (tableSymbol .factorial m) (pack .factorial a u v)]
  apply iff_of_eq
  apply congrArg (RelMap _)
  funext l
  cases l using Fin.addCases with
  | left l => simp [pack, Function.uncurry]
  | right l => fin_cases l <;> simp [pack]

private theorem tabTag (m : ℕ) [NeZero m] : tag (tableSymbol .factorial m).val = .tab m := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => cases m <;> rfl

theorem rowInv {a : Family m (width m) (Space A C)} {u v} (h : Row m a u v) :
    (∃ b : Family m (width m) A, ∃ x y, a = (fun i => Sum.inl ∘ b i) ∧
      u = .inl x ∧ v = .inl y ∧ Row m b x y) ∨
    (m = n ∧ ∃ (b : Fin m → Fin d) (x y : A), (∀ r, Source C (a r) (b r)) ∧
      u = .inl x ∧ v = .inl y ∧ Threshold (D.grade (mask b)) x ∧
      Threshold (D.row (mask b) (b 0)) y) := by
  rcases h with ⟨b,e,h⟩ | ⟨_,h⟩
  · left
    refine ⟨fun i j => b (RowTyping.pos m i j), b (RowTyping.out m 0), b (RowTyping.out m 1),
      ?_,?_,?_,?_⟩
    · funext i j
      simpa only [pack,RowTyping.pos,Function.uncurry, Fin.append_left,
        Equiv.symm_apply_apply, Function.comp_apply] using congrFun e (RowTyping.pos m i j)
    · simpa [pack,RowTyping.out] using congrFun e (RowTyping.out m 0)
    · simpa [pack,RowTyping.out] using congrFun e (RowTyping.out m 1)
    · rwa [Row,RowTyping.pack_raw]
  · rw [tabTag] at h
    obtain ⟨eq,b,i,x,y,s,hx,hy,he⟩ := h
    subst m
    have e := eq_of_heq he
    have ab : a = b := by
      funext r j
      simpa only [pack,RowTyping.pos,Function.uncurry, Fin.append_left,
        Equiv.symm_apply_apply, Function.comp_apply] using congrFun e (RowTyping.pos n r j)
    subst a
    exact .inr ⟨rfl,i,x,y,s,by simpa [pack,RowTyping.out] using congrFun e (RowTyping.out n 0),
      by simpa [pack,RowTyping.out] using congrFun e (RowTyping.out n 1),hx,hy⟩

theorem rowNew {a : Family n (width n) (Space A C)} {b : Fin n → Fin d} {x y : A}
    (s : ∀ r, Source C (a r) (b r)) (hx : Threshold (D.grade (mask b)) x)
    (hy : Threshold (D.row (mask b) (b 0)) y) : Row n a (.inl x) (.inl y) := by
  refine .inr ⟨?_,?_⟩
  · obtain ⟨j,hj⟩ := (s 0).ge (Set.mem_range_self (start n))
    exact ⟨RowTyping.pos n 0 j,by
      simp only [pack,RowTyping.pos,Function.uncurry,Fin.append_left,Equiv.symm_apply_apply,hj]
      rfl⟩
  · rw [tabTag]
    exact ⟨rfl,a,b,x,y,s,hx,hy,HEq.rfl⟩

theorem diagonalNew {a : Fin (width n) → Space A C} {i} (s : Source C a i) :
    Row n (fun _ => a) (.inl P.one) (.inl P.one) := by
  obtain ⟨g,e⟩ := (diagonal D id (n := n) i 1 1).mpr ⟨rfl,rfl⟩
  exact rowNew (b := fun _ => i) (fun _ => s)
    (show Threshold _ P.one from (show 1 = D.grade _ from g) ▸ P.first)
    (show Threshold _ P.one from (show 1 = D.row _ _ from e) ▸ P.first)

omit P [lang.Structure A] in
theorem bounds (b : Fin n → Fin d) :
    1 ≤ D.row (mask b) (b 0) ∧ D.row (mask b) (b 0) ≤ D.grade (mask b) ∧
      D.grade (mask b) ≤ n :=
  have h : b 0 ∈ mask b := mem_image_of_mem b (mem_univ _)
  ⟨D.positive h,D.le h,(D.bound _).trans (card_image_le.trans (by simp))⟩

theorem typing : RowTyping (Space A C) := by
  intro l nz a u v row
  rcases rowInv row with ⟨b,x,y,rfl,rfl,rfl,r⟩|⟨e,i,x,y,s,rfl,rfl,hx,hy⟩
  · obtain ⟨ve,li,⟨j,hj,kj,t⟩,⟨k,hk,kk,q⟩⟩ := P.laws.typing _ _ _ _ r
    refine ⟨fun p q => (vert _ _).mpr (.inl ⟨_,rfl,ve p q⟩), ?_,
      ⟨j,hj,kj,(th _ _).mpr ⟨_,rfl,t⟩⟩, ⟨k,hk,kk,(th _ _).mpr ⟨_,rfl,q⟩⟩⟩
    intro w hw p q f g ne
    obtain ⟨t,rfl,ht⟩ := (th _ _).mp hw
    exact (wt _ _ _ _).mpr (.inl ⟨_,_,_,rfl,rfl,rfl,li _ ht p q f g
      (fun e => ne (congrArg Sum.inl e))⟩)
  · subst l
    obtain ⟨pos,le,hi⟩ := bounds (D := D) i
    refine ⟨?_,?_,⟨_,pos.trans le,hi,(th _ _).mpr ⟨_,rfl,hx⟩⟩,
      ⟨_,pos,le.trans hi,(th _ _).mpr ⟨_,rfl,hy⟩⟩⟩
    · intro r j
      obtain ⟨k,e⟩ := coord (s r) j
      rw [e]
      exact rightVert _
    · intro t ht p q r j ne
      obtain ⟨u,rfl,hu⟩ := (th _ _).mp ht
      obtain rfl := (P.laws.order.singleton 0 (Nat.zero_le _)).unique hu P.zero
      obtain ⟨k,e⟩ := coord (s p) q
      obtain ⟨l,g⟩ := coord (s r) j
      rw [e,g] at ne ⊢
      exact (wt _ _ _ _).mpr (.inr ⟨rfl,⟨trivial,trivial,ne,.inl rfl⟩,
        by simp [edge,value]⟩)

theorem rowInside (a : Family n (width n) (Space A C))
    (right : ∃ i, a 0 (start n) = .inr i) (u v : Space A C) :
    Row n a u v ↔ ∃ b : Fin n → Fin d, (∀ r, Source C (a r) (b r)) ∧
      Threshold (D.grade (mask b)) u ∧ Threshold (D.row (mask b) (b 0)) v := by
  constructor
  · intro h
    rcases rowInv h with ⟨_,_,_,rfl,_⟩|⟨_,b,x,y,s,rfl,rfl,hx,hy⟩
    · obtain ⟨i,e⟩ := right
      cases e
    exact ⟨b,s,(th _ _).mpr ⟨_,rfl,hx⟩,(th _ _).mpr ⟨_,rfl,hy⟩⟩
  · rintro ⟨b,s,hx,hy⟩
    obtain ⟨x,rfl,tx⟩ := (th _ _).mp hx
    obtain ⟨y,rfl,ty⟩ := (th _ _).mp hy
    exact rowNew s tx ty

omit [lang.Structure A] P [NeZero n] in
theorem source_iff {a : Fin k → Fin C.m} (i : Fin d) :
    Source C (Sum.inr ∘ a : Fin k → Space A C) i ↔ univ.image a = C.s i := by
  classical
  unfold Source
  rw [← Survival.range_image,← Survival.range_image,coe_inj,edge_image,
    ← image_image,(image_injective Sum.inr_injective).eq_iff]

omit P in
private theorem threshold_index (P : Base A n) (i : Fin (n+1)) {x : A}
    (h : Threshold i.val x) {j : ℕ} (hj : j ≤ n) : Threshold j x ↔ i.val = j := by
  have hn := P.level
  refine ⟨fun t => ?_,fun e => e ▸ h⟩
  rcases lt_trichotomy i.val j with l|e|l
  · exact (P.laws.order.irrefl _ (increasing P.laws.order _ _ (by omega) l _ _ h t)).elim
  · exact e
  · exact (P.laws.order.irrefl _ (increasing P.laws.order _ _ (by omega) l _ _ t h)).elim

/-- A light set meeting the new block must lie entirely inside it. -/
theorem light_component {x : Fin k → Space A C} {t} (h : Light (n-1) x t)
    (ht : Threshold 0 t) {j : Fin k} {i} (e : x j = .inr i) (p : Fin k) :
    ∃ s, x p = .inr s := by
  by_cases eq : j = p
  · exact ⟨_,eq ▸ e⟩
  obtain ⟨u,rfl,hu⟩ := (th _ _).mp ht
  obtain rfl := (P.laws.order.singleton 0 (Nat.zero_le _)).unique hu P.zero
  have w := h.2 _ _ eq
  rw [e] at w
  have hl : P.lo ≠ P.high := fun g => P.laws.order.irrefl _ (g ▸ P.lt : Below P.high P.high)
  rcases (wt _ _ _ _).mp w with ⟨_,_,_,q,_⟩|⟨_,_,g⟩
  · cases q
  have v := Sum.inl.inj g
  cases ex : x p with
  | inl a => rw [ex] at v; exact (hl v).elim
  | inr b => exact ⟨_,rfl⟩

theorem tables : TableLaws admitted (Space A C) := by
  classical
  intro l k nz size x t ht light
  choose u eu hu using fun i => (th _ _).mp (ht i)
  have et : t = Sum.inl ∘ u := funext eu
  subst t
  by_cases left : ∀ i, ∃ a : A, x i = .inl a
  · choose b eb using left
    obtain rfl : x = Sum.inl ∘ b := funext eb
    have li : Light (l-1) b (u 0) := by
      constructor
      · intro i; simpa [vert] using light.1 i
      · intro i j ne; exact (oldWeight _ _ _ _).mp (light.2 i j ne)
    have eq : readTable (Sum.inl ∘ b : Fin k → Space A C) (Sum.inl ∘ u) = readTable b u :=
      funext fun a => funext fun i => funext fun j => propext (rowOld _ _ _)
    rw [eq]
    exact P.laws.tables _ _ size _ _ hu li
  · obtain ⟨j,hj⟩ := not_forall.mp left
    rcases (vert _ _).mp (light.1 j) with ⟨a,e,_⟩|⟨eq,r,hv⟩
    · exact (hj ⟨a,e⟩).elim
    have := NeZero.ne n
    have := NeZero.ne l
    have el : l = n := by omega
    subst l
    have right := light_component light ((th _ _).mpr ⟨_,rfl,hu 0⟩) hv
    choose f ef using right
    obtain rfl : x = Sum.inr ∘ f := funext ef
    have inj : Function.Injective f := fun i j e =>
      light.injective (weights (P := P)) (congrArg Sum.inr e)
    apply C.valid.permitted inj
    intro a i j
    unfold readTable
    rw [rowInside _ ⟨_,rfl⟩]
    apply exists_congr
    intro b
    obtain ⟨_,le,hi⟩ := bounds (D := D) b
    refine and_congr (forall_congr' fun r => source_iff (a := f ∘ a r) _) ?_
    simp [th]
    exact and_congr (threshold_index P i (hu i) hi) (threshold_index P j (hu j) (le.trans hi))

omit [lang.Structure A] P [NeZero n] [NeZero m] in
private theorem packed {α β : Type} (f : α → β) (z : α) (a : Fin (width m) → α)
    (y : Fin (width (m+1)) → α) :
    transferPack m (f z) (f ∘ a) (f ∘ y) = f ∘ transferPack m z a y := by
  funext i
  cases i using Fin.addCases with
  | left i => cases i using Fin.addCases <;> simp [transferPack]
  | right i => simp [transferPack]

omit [lang.Structure A] P [NeZero n] [NeZero m] in
private theorem unpack {α : Type} {z w : α} {a b : Fin (width m) → α}
    {y r : Fin (width (m+1)) → α}
    (e : transferPack m z a y = transferPack m w b r) : z = w ∧ a = b ∧ y = r := by
  refine ⟨?_, funext fun i => ?_, funext fun i => ?_⟩
  · simpa [transferPack] using congrFun e (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))
  · simpa [transferPack] using congrFun e (Fin.castAdd _ (Fin.natAdd 1 i))
  · simpa [transferPack] using congrFun e (Fin.natAdd _ i)

theorem transferOld (w : A) (b : Fin (width m) → A) (r : Fin (width (m+1)) → A) :
    transfer m (.inl w : Space A C) (Sum.inl ∘ b) (Sum.inl ∘ r) ↔ transfer m w b r := by
  unfold transfer
  rw [packed, old]

omit [lang.Structure A] P [NeZero n] in
private theorem trTag (m : ℕ) [NeZero m] : tag (transferSymbol m).val = .tr m := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ => rfl

theorem transferNew {z : A} (hz : Node n z) {a : Fin (width n) → Space A C}
    {i} (s : Source C a i) : transfer n (.inl z) a (fun _ => .inl z) := by
  refine .inr ⟨?_,?_⟩
  · obtain ⟨r,e⟩ := coord s (start n)
    exact ⟨Fin.castAdd _ (Fin.natAdd 1 (start n)),by simp [transferPack,e,edge]⟩
  · rw [trTag]
    exact ⟨rfl,z,a,i,hz,s,HEq.rfl⟩

theorem transferInv {z : Space A C} {a y} (tr : transfer m z a y) :
    (∃ w b r, z = .inl w ∧ a = Sum.inl ∘ b ∧ y = Sum.inl ∘ r ∧ transfer m w b r) ∨
    (m = n ∧ ∃ w i, z = .inl w ∧ Node m w ∧
      Set.range a = Set.range (edge C i : Fin (width n) → Space A C) ∧ y = fun _ => z) := by
  rcases tr with ⟨v,e,h⟩|⟨_,h⟩
  · obtain ⟨w,b,r,rfl⟩ := exists_transferPack m v
    rw [← packed] at e
    obtain ⟨ex,ea,ey⟩ := unpack e
    exact .inl ⟨w,b,r,ex,ea,ey,h⟩
  · rw [trTag] at h
    obtain ⟨eq,w,c,i,hw,s,he⟩ := h
    subst m
    obtain ⟨rfl,rfl,rfl⟩ := unpack (eq_of_heq he)
    exact .inr ⟨rfl,w,i,rfl,hw,s,rfl⟩

theorem definedInv {z : Space A C} {a y} (tr : DefinedTransfer m z a y) :
    ∃ w b r, z = .inl w ∧ a = Sum.inl ∘ b ∧ y = Sum.inl ∘ r ∧ DefinedTransfer m w b r := by
  rcases transferInv tr.1 with ⟨w,b,r,rfl,rfl,rfl,h⟩|⟨_,_,_,_,_,_,e⟩
  · refine ⟨w,b,r,rfl,rfl,rfl,h,?_⟩
    rintro rfl
    exact tr.2 rfl
  · exact (tr.2 e).elim

private theorem listed {a : Fin (width m) → A} {t : A} (s : MapClause.Listed m a t) :
    MapClause.Listed m (Sum.inl ∘ a : Fin (width m) → Space A C) (.inl t) :=
  ⟨(rowOld (fun _ => a) _ _).mpr s.1,
    fun i => (vert _ _).mpr (.inl ⟨_,rfl,s.2.1 i⟩), Sum.inl_injective.comp s.2.2⟩

omit [lang.Structure A] P [NeZero n] in
private theorem comp_inj {α β γ : Type} {a b : α → β}
    (e : (Sum.inl ∘ a : α → β ⊕ γ) = Sum.inl ∘ b) : a = b :=
  funext fun i => Sum.inl.inj (congrFun e i)

omit [lang.Structure A] P in
private theorem notOld (a : Fin k → A) (i : Fin d) :
    Set.range (Sum.inl ∘ a : Fin k → Space A C) ≠
      Set.range (edge C i : Fin (width n) → Space A C) := by
  intro eq
  obtain ⟨j,e⟩ := eq.ge (Set.mem_range_self (start n))
  cases e

theorem maps (L : MapLaws m A) : MapLaws m (Space A C) := by
  constructor
  · intro x a y s
    rcases transferInv s with ⟨w,b,r,rfl,rfl,rfl,tr⟩|⟨e,w,i,rfl,hw,sa,rfl⟩
    · obtain ⟨t,hw,ht,hb,out⟩ := L.typed _ _ _ tr
      refine ⟨.inl t,(nd _ _).mpr ⟨_,rfl,hw⟩,(th _ _).mpr ⟨_,rfl,ht⟩,listed hb,?_⟩
      rcases out with rfl|hy
      · exact .inl rfl
      · exact .inr (listed hy)
    · subst m
      refine ⟨.inl P.one,(nd _ _).mpr ⟨_,rfl,hw⟩,(th _ _).mpr ⟨_,rfl,P.first⟩,
        ⟨diagonalNew (i := i) sa,?_,Preimages.inj_range (edge_inj i) sa⟩,.inl rfl⟩
      intro j
      obtain ⟨k,hk⟩ := coord sa j
      rw [hk]
      exact rightVert _
  · intro x a y s σ τ
    rcases transferInv s with ⟨w,b,r,rfl,rfl,rfl,tr⟩|⟨e,w,i,rfl,hw,sa,rfl⟩
    · exact (transferOld w (b ∘ σ) (r ∘ τ)).mpr (L.perm _ _ _ tr σ τ)
    · subst m
      refine transferNew (i := i) hw ?_
      unfold Source
      rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
      exact sa
  · intro x a y y' s t
    rcases transferInv s with ⟨w,b,r,rfl,rfl,rfl,tr⟩|⟨_,_,i,_,_,sa,rfl⟩
    · rcases transferInv t with ⟨w',b',r',ex,ea,rfl,tr'⟩|⟨_,_,i,_,_,sa,_⟩
      · cases ex
        obtain rfl := comp_inj ea
        obtain ⟨τ,rfl⟩ := L.unique _ _ _ _ tr tr'
        exact ⟨τ,rfl⟩
      · exact (notOld _ _ sa).elim
    · rcases transferInv t with ⟨_,_,_,_,rfl,_⟩|⟨_,_,_,_,_,_,rfl⟩
      · exact (notOld _ _ sa).elim
      · exact ⟨Equiv.refl _,rfl⟩
  · rintro x a t ⟨hx,ht,ha⟩
    obtain ⟨w,rfl,hw⟩ := (nd _ _).mp hx
    rcases rowInv ha with ⟨b,u,v,ea,rfl,ev,r⟩|⟨e,i,_,_,s,_⟩
    · cases ev
      have eq : a = Sum.inl ∘ b 0 := congrFun ea 0
      have eb : b = fun _ => b 0 := funext fun i => comp_inj ((congrFun ea i).symm.trans eq)
      rw [eb] at r
      subst a
      have hu : Threshold 1 u := (unary _ _).mp ht
      obtain ⟨y,hy⟩ := L.total w (b 0) u ⟨hw,hu,r⟩
      exact ⟨_,(transferOld _ _ _).mpr hy⟩
    · subst m
      exact ⟨_,transferNew hw (s 0)⟩

private theorem belowOld (a b : A) :
    Below (.inl a : Space A C) (.inl b) ↔ Below a b := by simp [lt]

private theorem setWeight_inv {l : ℕ} {a b : Fin l → A} {u : Space A C}
    (s : SetWeight k (Set.range (Sum.inl ∘ a) ∪ Set.range (Sum.inl ∘ b)) u) :
    ∃ x, u = .inl x ∧ SetWeight k (Set.range a ∪ Set.range b) x := by
  let S := Set.range a ∪ Set.range b
  let T : Set (Space A C) := Set.range (Sum.inl ∘ a) ∪ Set.range (Sum.inl ∘ b)
  have mem (x : A) : (.inl x : Space A C) ∈ T ↔ x ∈ S := by
    simp [T,S,Set.mem_range]
  have up (x : A) (hx : x ∈ weightValues k S) :
      (.inl x : Space A C) ∈ weightValues k T := by
    rcases hx with t|⟨y,hy,z,hz,w⟩
    · exact .inl ((th _ _).mpr ⟨x,rfl,t⟩)
    · exact .inr ⟨_,(mem _).mpr hy,_,(mem _).mpr hz,(oldWeight _ _ _ _).mpr w⟩
  have down : ∃ x, u = .inl x ∧ x ∈ weightValues k S := by
    rcases s.1 with t|⟨y,hy,z,hz,w⟩
    · obtain ⟨x,rfl,tx⟩ := (th _ _).mp t
      exact ⟨x,rfl,.inl tx⟩
    · rcases (wt _ _ _ _).mp w with ⟨y',z',x,rfl,rfl,rfl,w'⟩ | ⟨_,p,_⟩
      · exact ⟨x,rfl,.inr ⟨_,(mem _).mp hy,_,(mem _).mp hz,w'⟩⟩
      · rcases hy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rcases hz with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
          simpa using p.2.2.2
  obtain ⟨x,rfl,hx⟩ := down
  exact ⟨x,rfl,hx,fun y hy l => s.2 _ (up y hy) ((belowOld _ _).mpr l)⟩

theorem mapWeights (L : MapWeightLaws m A) : MapWeightLaws m (Space A C) := by
  intro z a b y r f g u v hu hv
  obtain ⟨x,a',y',rfl,rfl,rfl,f'⟩ := definedInv f
  obtain ⟨w,b',r',e,rfl,rfl,g'⟩ := definedInv g
  cases e
  obtain ⟨s,rfl,hs⟩ := setWeight_inv hu
  obtain ⟨t,rfl,ht⟩ := setWeight_inv hv
  exact fun l => L _ _ _ _ _ f' g' s t hs ht ((belowOld _ _).mp l)

private theorem row_out {a : Family m (width m) A} {u v : Space A C}
    (r : Row m (fun i => Sum.inl ∘ a i) u v) : ∃ x y, u = .inl x ∧ v = .inl y := by
  rcases rowInv r with ⟨_,x,y,_,ex,ey,_⟩|⟨_,i,_,_,s,_⟩
  · exact ⟨x,y,ex,ey⟩
  · exact (notOld _ _ (s 0)).elim

theorem blocks (L : MapBlockLaws m A) : MapBlockLaws m (Space A C) := by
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
    obtain ⟨q,hq⟩ := src p ((rowOld (fun _ => Family.select b p) _ _).mp hp)
    exact ⟨q,(transferOld _ _ _).mpr hq⟩
  · intro q hq
    obtain ⟨p,hp⟩ := dst q ((rowOld (fun _ => Family.select r q) _ _).mp hq)
    exact ⟨p,(transferOld _ _ _).mpr hp⟩
  · intro i e
    simp only [Set.range_comp,Sum.inl_injective.image_injective.eq_iff] at e ⊢
    exact inj i e
  · intro u v
    constructor
    · intro hu
      obtain ⟨x,y,rfl,rfl⟩ := row_out (a := b) hu
      exact (rowOld (Family.pad r) _ _).mpr ((rows x y).mp ((rowOld b _ _).mp hu))
    · intro hu
      obtain ⟨x,y,rfl,rfl⟩ := row_out (a := Family.pad r) hu
      exact (rowOld b _ _).mpr ((rows x y).mpr ((rowOld (Family.pad r) _ _).mp hu))

/-- All rules, including S4 on every level of the diagram. -/
theorem laws : FiniteLaws P.height (Space A C) MapBlockLaws :=
  ⟨order,nodes,weights,typing,tables,fun i _ hi => maps (P.laws.maps i hi),
    fun i _ hi => mapWeights (P.laws.mapWeights i hi),fun i _ hi => blocks (P.laws.blocks i hi)⟩

def root (A : Type) (C : Copy n D) : Set (Space A C) := Set.range Sum.inl

theorem closed {S : Set (Space A C)} (sub : root A C ⊆ S) : ClosedThrough P.height S := by
  constructor
  · intro i _ x _ p h
    obtain ⟨_,b,_,rfl,_⟩ := (par _ _ _).mp h
    exact sub ⟨b,rfl⟩
  · intro m nz hm z _ a _ y tr
    rcases transferInv tr with ⟨_,_,_,_,_,rfl,_⟩|⟨_,_,_,rfl,_,_,rfl⟩ <;>
      rintro _ ⟨j,rfl⟩ <;> exact sub ⟨_,rfl⟩
  · intro i _ x h
    obtain ⟨_,rfl,_⟩ := (th _ _).mp h
    exact sub ⟨_,rfl⟩
  · intro i _ x _ y _ u h
    obtain ⟨_,_,_,_,_,rfl,_⟩ := (sim _ _ _ _).mp h
    exact sub ⟨_,rfl⟩
  · intro i _ x _ y _ u h
    rcases (wt _ _ _ _).mp h with ⟨_,_,_,_,_,rfl,_⟩|⟨_,_,rfl⟩ <;>
      exact sub ⟨_,rfl⟩

theorem retained (keep : ∀ x : A, Retained P.height x) (x : Space A C) :
    Retained P.height x := by
  cases x with
  | inl a =>
    rcases keep a with o|⟨i,hi,h⟩|⟨i,hi,h⟩
    · exact .inl ((ord _).mpr ⟨_,rfl,o⟩)
    · exact .inr (.inl ⟨_,hi,(nd _ _).mpr ⟨_,rfl,h⟩⟩)
    · exact .inr (.inr ⟨_,hi,(vert _ _).mpr (.inl ⟨_,rfl,h⟩)⟩)
  | inr p =>
    exact .inr (.inr ⟨n-1,(Nat.sub_lt (NeZero.pos n) (by decide)).trans_le P.level,rightVert p⟩)

private theorem extra_supported (H : Construction.Good P.height A) (v : Fin k → Space A C)
    (r : UnsignedCode.Symbol) (e : extra P v (tag r)) :
    r.1 ≤ P.height ∧ Unmarked r.1 r.2 := by
  have level := P.level
  have pos := NeZero.pos n
  match r with
  | ⟨0,_⟩ => exact False.elim e
  | ⟨1,s⟩ =>
    cases s <;> first
      | exact False.elim e
      | exact ⟨show 1 ≤ P.height by omega,by intro eq; cases eq⟩
  | ⟨j+2,.inl s⟩ =>
    cases s <;> first
      | exact False.elim e
      | obtain ⟨eq,_⟩ := e
        exact ⟨show j+2 ≤ P.height by omega,by intro bad; cases bad⟩
  | ⟨_+2,.inr .parent⟩ => exact False.elim e
  | ⟨j+2,.inr .transport⟩ =>
    obtain ⟨eq,z,_,_,hz,_⟩ := e
    have t := ((mem_unmarkedSymbols _ _).mp
      (H.supported (SortTag.nodes n).symbol ![z] hz)).1
    have bound : n < P.height := by cases n <;> exact t
    exact ⟨show j+2 ≤ P.height by omega,by intro bad; cases bad⟩

/-- This is a finite extension in the unmarked signature. In particular
at height n there are no node selectors acting out of the top level. -/
theorem good (H : Construction.Good P.height A) : Construction.Good P.height (Space A C) := by
  refine ⟨laws,retained H.retained,?_⟩
  intro k r v h
  rcases h with ⟨a,_,old⟩ | ⟨_,new⟩
  · exact H.supported _ _ old
  · exact (mem_unmarkedSymbols _ _).mpr (extra_supported H v r.val new)

/-- Inclusion of the old diagram as an induced substructure. -/
def inclusion : A ↪[lang] Space A C where
  toEmbedding := Function.Embedding.inl
  map_fun' := fun {_} f => nomatch f
  map_rel' := fun {_} {r} {v} => old r v

/-- A finite extension by just the support of the prescribed block. A
row mentioning a new point is completely determined by this block, and
every defined transfer (at any transition) already came from the base. -/
structure Adjoined {B : Type} [lang.Structure B] [DecidableEq B] (h n : ℕ) [NeZero n]
    (v : A) (D : Data (Fin d)) (e : A ↪[lang] B) (s : Fin d → Finset B) : Prop where
  good : Construction.Good h B
  valid : Presentation n D s
  fresh : Disjoint (Set.range e) (↑(univ.biUnion s) : Set B)
  cover : Set.range e ∪ (↑(univ.biUnion s) : Set B) = Set.univ
  closed : ∀ U : Set B, Set.range e ⊆ U → ClosedThrough h U
  vertices : ∀ x ∈ univ.biUnion s, Vertex (n-1) x
  light : LightSet (n-1) (↑(univ.biUnion s) : Set B)
  cross : ∀ x : A, Vertex (n-1) x → ∀ y ∈ univ.biUnion s, Weight (n-1) (e x) y (e v)
  read : ∀ a : Family n (width n) B, (∃ i j, a i j ∈ univ.biUnion s) →
    ∀ u w, Row n a u w ↔ ∃ b : Fin n → Fin d, (∀ i, univ.image (a i) = s (b i)) ∧
      Threshold (D.grade (mask b)) u ∧ Threshold (D.row (mask b) (b 0)) w
  undefined : ∀ z : B, Node n z → ∀ (a : Fin (width n) → B) i,
    univ.image a = s i → transfer n z a (fun _ => z)
  defined_old : ∀ (m : ℕ) [NeZero m] (z : B) a y, DefinedTransfer m z a y →
    ∃ w b r, z = e w ∧ a = e ∘ b ∧ y = e ∘ r ∧ DefinedTransfer m w b r

theorem adjoined [DecidableEq A] (H : Construction.Good P.height A) :
    Adjoined P.height n P.high D (inclusion (C := C)) (fun i => (C.s i).image Sum.inr) := by
  let s := fun i => (C.s i).image (Sum.inr : Fin C.m → Space A C)
  have cover : (↑(univ.biUnion s) : Set (Space A C)) = Set.range Sum.inr := by
    unfold s
    rw [← biUnion_image,C.cover,Survival.range_image]
  have right (x) (hx : x ∈ univ.biUnion s) : ∃ i, x = Sum.inr i := by
    obtain ⟨i,hi⟩ := cover.le hx
    exact ⟨i,hi.symm⟩
  have src (a : Fin (width n) → Space A C) (i) :
      Source C a i ↔ univ.image a = s i := by
    unfold Source s
    rw [← Survival.range_image,← Survival.range_image,coe_inj,edge_image]
  refine ⟨good H,C.valid.push Sum.inr_injective,?_,?_,fun _ => closed,?_,?_,?_,?_,?_,
    fun _ _ _ _ _ => definedInv⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ hx
    obtain ⟨_,eq⟩ := right _ hx
    cases eq
  · change root A C ∪ (↑(univ.biUnion s) : Set (Space A C)) = Set.univ
    rw [cover]
    apply Set.eq_univ_of_forall
    rintro (x|i)
    · exact .inl ⟨x,rfl⟩
    · exact .inr ⟨i,rfl⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := right x hx
    exact rightVert _
  · intro x hx y hy u w
    obtain ⟨i,rfl⟩ := right x hx
    obtain ⟨j,rfl⟩ := right y hy
    rcases (wt _ _ _ _).mp w with ⟨_,_,_,eq,_⟩|⟨_,_,rfl⟩
    · cases eq
    exact (th _ _).mpr ⟨_,rfl,P.zero⟩
  · intro x hx y hy
    obtain ⟨j,rfl⟩ := right y hy
    change Weight (n-1) (.inl x : Space A C) (.inr j) (.inl P.high)
    exact (wt _ _ _ _).mpr (.inr ⟨rfl,⟨hx,trivial,(by simp),.inr rfl⟩,rfl⟩)
  · rintro a ⟨i,j,hij⟩ u w
    constructor
    · intro h
      rcases rowInv h with ⟨_,_,_,rfl,_⟩|⟨_,b,x,y,sa,rfl,rfl,hx,hy⟩
      · obtain ⟨_,eq⟩ := right _ hij
        cases eq
      exact ⟨b,fun r => (src _ _).mp (sa r),(th _ _).mpr ⟨_,rfl,hx⟩,
        (th _ _).mpr ⟨_,rfl,hy⟩⟩
    · rintro ⟨b,sa,hx,hy⟩
      obtain ⟨x,rfl,tx⟩ := (th _ _).mp hx
      obtain ⟨y,rfl,ty⟩ := (th _ _).mp hy
      exact rowNew (b := b) (fun r => (src _ _).mpr (sa r)) tx ty
  · intro z hz a i ha
    obtain ⟨w,rfl,hw⟩ := (nd _ _).mp hz
    exact transferNew hw ((src _ i).mpr ha)

omit P in
/-- Adjoin an arbitrary admissible block, using a chosen high value of
the old order. No new order elements or nodes are required. -/
theorem adjoin [Finite A] {h : ℕ} (H : Construction.Good h A) (hn : n ≤ h)
    (v : A) (high : ∃ t, Threshold n t ∧ Below t v) (hp : Admissible D) (bound : d ≤ n) :
    ∃ (B : Type) (_ : Finite B) (_ : lang.Structure B) (_ : DecidableEq B)
      (e : A ↪[lang] B) (s : Fin d → Finset B), Adjoined h n v D e s := by
  classical
  obtain ⟨C⟩ := exists_copy hp bound
  let P := Base.of_high H.laws hn v high
  exact ⟨Space A C,inferInstance,model P C,inferInstance,_,_,adjoined (P := P) (C := C) H⟩

omit P in
/-- Below the top level, use the next threshold as the cross-weight. -/
theorem adjoin_below [Finite A] {h : ℕ} (H : Construction.Good h A) (hn : n < h)
    (hp : Admissible D) (bound : d ≤ n) :
    ∃ v : A, Threshold (n+1) v ∧
      ∃ (B : Type) (_ : Finite B) (_ : lang.Structure B) (_ : DecidableEq B)
        (e : A ↪[lang] B) (s : Fin d → Finset B), Adjoined h n v D e s := by
  let P := Base.of_lt H.laws hn
  exact ⟨P.high,(H.laws.order.singleton _ hn).choose_spec.1,
    adjoin H hn.le P.high P.gap hp bound⟩

variable {M : Type} [lang.Structure M]

/-- Use the old carrier as root. The heavy cross-weight belongs to
the base already, so this extension adds no order elements. -/
theorem realize [Finite A] (dst : Laws M) (keep : ∀ x : A, Retained P.height x)
    {f : A → M} (hf : (Restriction.diagram P.height (id : A → A)).Matches f) :
    ∃ g : Space A C → M, (Restriction.diagram P.height (id : Space A C → Space A C)).Matches g ∧
      ∀ x : A, g (.inl x) = f x := by
  have oldMatch : (Restriction.diagram P.height (Sum.inl : A → Space A C)).Matches f := by
    refine ⟨hf.1,fun s a => (hf.2 s a).trans (old _ a).symm⟩
  refine dst.extend_many_same_order_along ((NeZero.pos n).trans_le P.level) laws (retained keep)
    Sum.inl_injective (closed Set.Subset.rfl) ?_ oldMatch
  intro x hx
  obtain ⟨a,rfl,_⟩ := (ord _).mp hx
  exact ⟨_,rfl⟩

end VCSimpler.FO.Auxiliary.DisjointBlock
