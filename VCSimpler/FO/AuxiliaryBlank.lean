module

public import VCSimpler.FO.AuxiliaryPreimages
public import VCSimpler.FO.AuxiliaryManyPoints
public import VCSimpler.FO.AuxiliaryStable

/-! # Isolated edges with undefined images

Over a closed diagram through height n+1 add disjoint copies of a single
level n edge. All pairs crossing between copies or to the base have a
prescribed weight above t_n. Every old selector is undefined on each
new edge. No defined map acquires an additional pair.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Blank

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset UnsignedCode
open UnsignedCode.ForRule (pack tableSymbol)
open Preimages (Space edge edge_inj start Source coord Tag tag)

variable {A I : Type} {n k m : ℕ} [lang.Structure A] [NeZero n]

/-- The high value may be chosen freely in the old order above t_n. -/
class Base (A : Type) [lang.Structure A] (n : ℕ) [NeZero n] where
  laws : FiniteLaws (n+1) A MapBlockLaws
  lo : A
  one : A
  high : A
  zero : Threshold 0 lo
  first : Threshold 1 one
  lt : Below lo high
  gap : ∃ t, Threshold n t ∧ Below t high

variable [P : Base A n]

def eligible : Space A I n → Prop
  | .inl a => Vertex (n-1) a
  | .inr _ => True

def freshPair (x y : Space A I n) : Prop :=
  eligible x ∧ eligible y ∧ x ≠ y ∧ (x.isRight = true ∨ y.isRight = true)

open scoped Classical in
noncomputable def value (P : Base A n) : Space A I n → Space A I n → A
  | .inr (i,_), .inr (j,_) => if i = j then P.lo else P.high
  | _, _ => P.high

def extra (P : Base A n) (v : Fin k → Space A I n) : Tag → Prop
  | .vert m => m = n-1 ∧ ∃ i j, HEq v ![(edge i j : Space A I n)]
  | .wt m => m = n-1 ∧ ∃ x y : Space A I n, freshPair x y ∧
      HEq v ![x,y,.inl (value P x y)]
  | .tab m => m = n ∧ ∃ (a : Family n (width n) (Space A I n)) (i : I),
      (∀ j, Source (a j) i) ∧ HEq v (pack .factorial a (.inl P.one) (.inl P.one))
  | .tr m => m = n ∧ ∃ (z : A) (a : Fin (width n) → Space A I n) (i : I),
      Node n z ∧ Source a i ∧ HEq v (transferPack n (.inl z) a (fun _ => .inl z))
  | .other => False

@[instance_reducible] def model (P : Base A n) (I : Type) : lang.Structure (Space A I n) where
  RelMap {k} r v := (∃ a : Fin k → A, v = Sum.inl ∘ a ∧ RelMap r a) ∨
    (∃ j, (v j).isRight = true) ∧ extra P v (tag r.val)

local instance inst : lang.Structure (Space A I n) := model P I

theorem old (r : lang.Relations k) (a : Fin k → A) :
    RelMap r (Sum.inl ∘ a : Fin k → Space A I n) ↔ RelMap r a := by
  refine ⟨?_, fun h => .inl ⟨a, rfl, h⟩⟩
  rintro (⟨b,e,h⟩ | ⟨⟨j,hj⟩,_⟩)
  · obtain rfl : a = b := funext fun i => Sum.inl.inj (congrFun e i)
    exact h
  · cases hj

private theorem unary (r : lang.Relations 1) (x : A) :
    RelMap r ![(.inl x : Space A I n)] ↔ RelMap r ![x] := by
  rw [← old (I := I) (n := n) r ![x] ]
  exact iff_of_eq (congrArg (RelMap r) (by funext i; fin_cases i; rfl))

private theorem plain (r : lang.Relations 1) (hr : tag r.val = .other) (x : Space A I n) :
    RelMap r ![x] ↔ ∃ a, x = .inl a ∧ RelMap r ![a] := by
  cases x with
  | inl a => simp [unary]
  | inr b =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro (⟨a,e,_⟩ | ⟨_,h⟩)
    · cases congrFun e 0
    · rw [hr] at h
      exact h

theorem ord (x : Space A I n) : InOrder x ↔ ∃ a, x = .inl a ∧ InOrder a :=
  plain _ rfl x

theorem th (i : ℕ) (x : Space A I n) :
    Threshold i x ↔ ∃ a, x = .inl a ∧ Threshold i a :=
  plain (thresholdSymbol i) (by match i with | 0 | 1 | _+2 => rfl) x

theorem nd (i : ℕ) (x : Space A I n) :
    Node i x ↔ ∃ a, x = .inl a ∧ Node i a :=
  plain (SortTag.nodes i).symbol (by cases i <;> rfl) x

theorem vert (m : ℕ) (x : Space A I n) :
    Vertex m x ↔ (∃ a, x = .inl a ∧ Vertex m a) ∨
      m = n-1 ∧ ∃ i j, x = edge i j := by
  cases x with
  | inl a => simp [Vertex, InSort, unary, edge]
  | inr b =>
    have ht : tag (SortTag.vertices m).symbol.val = .vert m := by cases m <;> rfl
    constructor
    · rintro (⟨a,e,_⟩ | ⟨_,h⟩)
      · cases congrFun e 0
      rw [ht] at h
      obtain ⟨eq,i,j,e⟩ := h
      exact .inr ⟨eq,i,j,congrFun (eq_of_heq e) 0⟩
    · rintro (⟨a,e,_⟩ | ⟨eq,i,j,e⟩)
      · cases e
      refine .inr ⟨⟨0,rfl⟩,?_⟩
      rw [ht]
      exact ⟨eq,i,j,by rw [e]⟩

private theorem two (r : lang.Relations 2) (hr : tag r.val = .other) (x y : Space A I n) :
    RelMap r ![x,y] ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ RelMap r ![a,b] := by
  constructor
  · rintro (⟨a,e,h⟩ | ⟨_,h⟩)
    · exact ⟨a 0,a 1,congrFun e 0,congrFun e 1,
        (show a = ![a 0,a 1] by funext i; fin_cases i <;> rfl) ▸ h⟩
    · rw [hr] at h; exact False.elim h
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact .inl ⟨![a,b], by funext i; fin_cases i <;> rfl, h⟩

theorem lt (x y : Space A I n) :
    Below x y ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ Below a b := two ltSymbol rfl x y

theorem par (i : ℕ) (x y : Space A I n) :
    Parent i x y ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ Parent i a b :=
  two (parentSymbol i) rfl x y

theorem sim (i : ℕ) (x y u : Space A I n) :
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

theorem wt (i : ℕ) (x y u : Space A I n) :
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
    InSort s (.inl x : Space A I n) ↔ InSort s x := unary _ _

theorem sortNew (s : SortTag) (x : I × Fin (width n)) :
    InSort s (.inr x : Space A I n) → s = .vertices (n-1) := by
  cases s with
  | order => simp [← show InOrder (.inr x : Space A I n) = InSort .order (.inr x) from rfl, ord]
  | nodes i => exact fun h => by obtain ⟨_,e,_⟩ := (nd i _).mp h; cases e
  | vertices i =>
    intro h
    rcases (vert i _).mp h with ⟨_,e,_⟩ | ⟨e,_⟩
    · cases e
    · rw [e]

theorem order : FiniteOrderLaws (n+1) (Space A I n) := by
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

theorem nodes : NodeLaws (Space A I n) := by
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
    Weight i (.inl a : Space A I n) (.inl b) (.inl t) ↔ Weight i a b t := by
  simp [wt,freshPair]

private theorem rightVert (p : I × Fin (width n)) : Vertex (n-1) (.inr p : Space A I n) :=
  (vert _ _).mpr (.inr ⟨rfl,p.1,p.2,rfl⟩)

private theorem ofEligible (x : Space A I n) (h : eligible x) : Vertex (n-1) x := by
  cases x with
  | inl a => exact (vert _ _).mpr (.inl ⟨_,rfl,h⟩)
  | inr p => exact rightVert p

private theorem value_cases (x y : Space A I n) : value P x y = P.lo ∨ value P x y = P.high := by
  classical
  cases x <;> cases y <;> simp [value]
  tauto

theorem weights : WeightLaws (Space A I n) := by
  classical
  have w := P.laws.weights
  have o := P.laws.order
  have hi := o.typed _ _ P.lt
  constructor
  · simp only [vert,wt]
    rintro i _ _ (⟨x,rfl,hx⟩|⟨e,j,r,rfl⟩) (⟨y,rfl,hy⟩|⟨g,k,s,rfl⟩) ne
    · obtain ⟨t,ht⟩ := w.total _ _ _ hx hy (fun e => ne (congrArg Sum.inl e))
      exact ⟨_,.inl ⟨_,_,_,rfl,rfl,rfl,ht⟩⟩
    · subst i
      exact ⟨_,.inr ⟨rfl,⟨hx,trivial,ne,.inr rfl⟩,rfl⟩⟩
    · subst i
      exact ⟨_,.inr ⟨rfl,⟨trivial,hy,ne,.inl rfl⟩,rfl⟩⟩
    · exact ⟨_,.inr ⟨e,⟨trivial,trivial,ne,.inl rfl⟩,rfl⟩⟩
  · intro i x y u hx
    rcases (wt _ _ _ _).mp hx with ⟨a,b,t,rfl,rfl,rfl,h⟩|⟨rfl,p,rfl⟩
    · simpa [vert,edge,ord] using w.typed _ _ _ _ h
    · refine ⟨ofEligible _ p.1,ofEligible _ p.2.1,p.2.2.1,(ord _).mpr ⟨_,rfl,?_⟩⟩
      rcases value_cases (P := P) x y with e|e
      · exact e.symm ▸ hi.1
      · exact e.symm ▸ hi.2
  · simp only [wt]
    rintro i x y u (⟨a,b,t,rfl,rfl,rfl,h⟩|⟨rfl,p,rfl⟩)
    · exact .inl ⟨_,_,_,rfl,rfl,rfl,w.symm _ _ _ _ h⟩
    · refine .inr ⟨rfl,⟨p.2.1,p.1,Ne.symm p.2.2.1,p.2.2.2.symm⟩,?_⟩
      cases x <;> cases y <;> simp [value,eq_comm]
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
    Row m (fun i => Sum.inl ∘ a i : Family m (width m) (Space A I n)) (.inl u) (.inl v) ↔
      Row m a u v := by
  unfold Row
  rw [← old (I := I) (n := n) (tableSymbol .factorial m) (pack .factorial a u v)]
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

theorem rowInv {a : Family m (width m) (Space A I n)} {u v} (h : Row m a u v) :
    (∃ b : Family m (width m) A, ∃ x y, a = (fun i => Sum.inl ∘ b i) ∧
      u = .inl x ∧ v = .inl y ∧ Row m b x y) ∨
    (m = n ∧ ∃ i : I, (∀ r, Set.range (a r) = Set.range (edge i : Fin (width n) → Space A I n)) ∧
      u = .inl P.one ∧ v = .inl P.one) := by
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
    obtain ⟨eq,b,i,s,he⟩ := h
    subst m
    have e := eq_of_heq he
    have ab : a = b := by
      funext r j
      simpa only [pack,RowTyping.pos,Function.uncurry, Fin.append_left,
        Equiv.symm_apply_apply, Function.comp_apply] using congrFun e (RowTyping.pos n r j)
    subst a
    exact .inr ⟨rfl,i,s,by simpa [pack,RowTyping.out] using congrFun e (RowTyping.out n 0),
      by simpa [pack,RowTyping.out] using congrFun e (RowTyping.out n 1)⟩

theorem rowNew {a : Family n (width n) (Space A I n)} {i : I} (s : ∀ r, Source (a r) i) :
    Row n a (.inl P.one) (.inl P.one) := by
  refine .inr ⟨?_,?_⟩
  · obtain ⟨j,hj⟩ := (s 0).ge (Set.mem_range_self (start n))
    exact ⟨RowTyping.pos n 0 j,by
      simp only [pack,RowTyping.pos,Function.uncurry,Fin.append_left,Equiv.symm_apply_apply,hj]
      rfl⟩
  · rw [tabTag]
    exact ⟨rfl,a,i,s,HEq.rfl⟩

theorem typing : RowTyping (Space A I n) := by
  intro l nz a u v row
  rcases rowInv row with ⟨b,x,y,rfl,rfl,rfl,r⟩|⟨e,i,s,rfl,rfl⟩
  · obtain ⟨ve,li,⟨j,hj,kj,t⟩,⟨k,hk,kk,q⟩⟩ := P.laws.typing _ _ _ _ r
    refine ⟨fun p q => (vert _ _).mpr (.inl ⟨_,rfl,ve p q⟩), ?_,
      ⟨j,hj,kj,(th _ _).mpr ⟨_,rfl,t⟩⟩, ⟨k,hk,kk,(th _ _).mpr ⟨_,rfl,q⟩⟩⟩
    intro w hw p q f g ne
    obtain ⟨t,rfl,ht⟩ := (th _ _).mp hw
    exact (wt _ _ _ _).mpr (.inl ⟨_,_,_,rfl,rfl,rfl,li _ ht p q f g
      (fun e => ne (congrArg Sum.inl e))⟩)
  · subst l
    have gr : ∃ j, 1 ≤ j ∧ j ≤ n ∧ Threshold j (.inl P.one : Space A I n) :=
      ⟨1,le_rfl,NeZero.pos n,(th _ _).mpr ⟨_,rfl,P.first⟩⟩
    refine ⟨?_,?_,gr,gr⟩
    · intro r j
      obtain ⟨k,e⟩ := coord (s r) j
      exact (vert _ _).mpr (.inr ⟨rfl,i,k,e⟩)
    · intro t ht p q r j ne
      obtain ⟨u,rfl,hu⟩ := (th _ _).mp ht
      obtain rfl := (P.laws.order.singleton 0 (Nat.zero_le _)).unique hu P.zero
      obtain ⟨k,e⟩ := coord (s p) q
      obtain ⟨l,g⟩ := coord (s r) j
      rw [e,g] at ne ⊢
      exact (wt _ _ _ _).mpr (.inr ⟨rfl,⟨trivial,trivial,ne,.inl rfl⟩,
        by simp [edge,value]⟩)

omit [lang.Structure A] P in
private theorem emptyTable {q : Table m k} (no : ∀ a i j, ¬ q a i j) :
    Permitted admitted q := by
  refine ⟨0,Nat.zero_le _,baseData 0,admissible_empty,Fin.elim0,fun i => i.elim0,
    fun i => i.elim0,?_,?_,?_⟩
  · intro B
    exact ⟨fun _ => ⟨∅,by ext i; exact i.elim0⟩,fun _ => trivial⟩
  · intro B _
    obtain rfl : B = ∅ := by ext i; exact i.elim0
    simp
  · intro a i j
    exact ⟨fun h => (no a i j h).elim,fun ⟨b,_⟩ => (b 0).elim0⟩

omit [lang.Structure A] P in
private theorem singleTable {q : Table m k} (U : Finset (Fin k)) (hu : U.card = width m)
    (read : ∀ a i j, q a i j ↔ (∀ r, univ.image (a r) = U) ∧ i.val = 1 ∧ j.val = 1) :
    Permitted admitted q := by
  refine ⟨1,NeZero.pos m,baseData 1,admissible_singleton,fun _ => U,
    fun _ _ _ => Subsingleton.elim _ _,fun _ => hu,?_,?_,?_⟩
  · intro B
    refine ⟨fun _ => ?_,fun _ => trivial⟩
    by_cases h : (0 : Fin 1) ∈ B
    · refine ⟨U,?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      simp [Supports.trace,h]
    · have pos : 0 < U.card := hu.symm ▸ (show 0 < width m from (start m).isLt)
      refine ⟨∅,?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      simp [Supports.trace,h,card_pos.mp pos |>.ne_empty]
  · intro B _
    rcases B.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    have e : B = {i} := by ext j; rw [Subsingleton.elim j i]; simp [hi]
    rw [e, singleton_biUnion,hu,card_singleton,Nat.add_sub_cancel,Nat.factorial_succ]
    change m * m.factorial = (m+1) * m.factorial - m.factorial
    rw [Nat.add_mul,one_mul,Nat.add_sub_cancel]
  · intro a i j
    rw [read]
    have d := diagonal (baseData 1) id (n := m) 0 i.val j.val
    constructor
    · exact fun h => ⟨fun _ => 0,h.1,d.mpr h.2⟩
    · rintro ⟨b,hb,eq⟩
      obtain rfl : b = fun _ => 0 := Subsingleton.elim _ _
      exact ⟨hb,d.mp eq⟩

omit P in
theorem orderValue_inj (P : Base A n) (i : Fin (n+1)) (h : Threshold i.val P.one) :
    i.val = 1 := by
  have inc (a b : ℕ) (hb : b ≤ n+1) (lt : a < b) (x y : A) (hx : Threshold a x)
      (hy : Threshold b y) : Below x y := by
    induction b, lt using Nat.le_induction generalizing y with
    | base => exact P.laws.order.increasing a hb x y hx hy
    | succ b le ih =>
      obtain ⟨t,ht,_⟩ := P.laws.order.singleton b (by omega)
      exact P.laws.order.trans _ _ _ (ih (by omega) _ ht)
        (P.laws.order.increasing _ hb _ _ ht hy)
  rcases lt_trichotomy i.val 1 with l|e|l
  · exact (P.laws.order.irrefl _ (inc _ _ (by omega) l _ _ h P.first)).elim
  · exact e
  · exact (P.laws.order.irrefl _ (inc _ _ (by omega) l _ _ P.first h)).elim

private theorem rowInside (r : I) (a : Family n (width n) (Space A I n))
    (fresh : ∀ j, ∃ k, a 0 j = edge r k) (u v : Space A I n) :
    Row n a u v ↔ (∀ i, Source (a i) r) ∧ u = .inl P.one ∧ v = .inl P.one := by
  obtain ⟨k,hk⟩ := fresh (start n)
  constructor
  · intro h
    rcases rowInv h with ⟨_,_,_,rfl,_⟩|⟨_,i,s,e,f⟩
    · cases hk
    · obtain ⟨j,hj⟩ := coord (s 0) (start n)
      obtain rfl := (Prod.mk.inj (Sum.inr.inj (hj.symm.trans hk))).1
      exact ⟨s,e,f⟩
  · rintro ⟨s,rfl,rfl⟩
    exact rowNew s

/-- The light sets that see a new vertex are contained in its component. -/
theorem light_component {x : Fin k → Space A I n} {t} (h : Light (n-1) x t)
    (ht : Threshold 0 t) {j : Fin k} {i : I} {r} (e : x j = edge i r) (p : Fin k) :
    ∃ s, x p = edge i s := by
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
  | inr b =>
    rcases b with ⟨b,s⟩
    rw [ex] at v
    have same : i = b := by
      by_contra ne
      exact hl (by simpa [value,edge,ne] using v)
    exact ⟨s,by rw [same]; rfl⟩

theorem tables : TableLaws admitted (Space A I n) := by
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
      · intro i; simpa [vert,edge] using light.1 i
      · intro i j ne; exact (oldWeight _ _ _ _).mp (light.2 i j ne)
    have eq : readTable (Sum.inl ∘ b : Fin k → Space A I n) (Sum.inl ∘ u) = readTable b u :=
      funext fun a => funext fun i => funext fun j => propext (rowOld _ _ _)
    rw [eq]
    exact P.laws.tables _ _ size _ _ hu li
  · obtain ⟨j,hj⟩ := not_forall.mp left
    rcases (vert _ _).mp (light.1 j) with ⟨a,e,_⟩|⟨eq,r,v,hv⟩
    · exact (hj ⟨a,e⟩).elim
    have := NeZero.ne n
    have := NeZero.ne l
    have el : l = n := by omega
    subst l
    have right := light_component light ((th _ _).mpr ⟨_,rfl,hu 0⟩) hv
    have read (a : Lists n k) (p q) :
        readTable x (Sum.inl ∘ u) a p q ↔ (∀ i, Source (x ∘ a i) r) ∧
          u p = P.one ∧ u q = P.one :=
      (rowInside r (fun i => x ∘ a i) (fun t => right (a 0 t)) _ _).trans
        (and_congr Iff.rfl (and_congr ⟨Sum.inl.inj,congrArg Sum.inl⟩
          ⟨Sum.inl.inj,congrArg Sum.inl⟩))
    by_cases ex : ∃ a : Lists n k, ∃ i j, readTable x (Sum.inl ∘ u) a i j
    · obtain ⟨a,i,j,h⟩ := ex
      have s := ((read a i j).mp h).1
      let U := univ.image (a 0)
      have inj := Light.injective (weights (P := P)) light
      have iffS (b : Fin (width n) → Fin k) : Source (x ∘ b) r ↔ univ.image b = U := by
        unfold Source
        rw [← show Set.range (x ∘ a 0) = _ from s 0,Set.range_comp,Set.range_comp,
          inj.image_injective.eq_iff,← Survival.range_image,← Survival.range_image]
        exact coe_inj
      have card : U.card = width n := by
        have eq : univ.image (x ∘ a 0) = univ.image (edge r : Fin (width n) → Space A I n) := by
          apply coe_injective
          rw [Survival.range_image,Survival.range_image]
          exact s 0
        have H := congrArg Finset.card eq
        rw [card_image_of_injective _ (edge_inj _),card_univ,Fintype.card_fin,
            ← image_image,card_image_of_injective _ inj] at H
        exact H
      have one (i : Fin (n+1)) : u i = P.one ↔ i.val = 1 := by
        constructor
        · intro e
          have hh := hu i
          rw [e] at hh
          have := (orderValue_inj P i hh)
          exact this
        · intro e
          have hh := hu i
          rw [e] at hh
          exact (P.laws.order.singleton 1 (by omega)).unique hh P.first
      apply singleTable U card
      intro b l j
      rw [read,one,one]
      exact and_congr (forall_congr' fun i => iffS (b i)) Iff.rfl
    · exact emptyTable fun a i j h => ex ⟨a,i,j,h⟩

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
    transfer m (.inl w : Space A I n) (Sum.inl ∘ b) (Sum.inl ∘ r) ↔ transfer m w b r := by
  unfold transfer
  rw [packed, old]

omit [lang.Structure A] P [NeZero n] in
private theorem trTag (m : ℕ) [NeZero m] : tag (transferSymbol m).val = .tr m := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ => rfl

theorem transferNew {z : A} (hz : Node n z) {a : Fin (width n) → Space A I n}
    {i} (s : Source a i) : transfer n (.inl z) a (fun _ => .inl z) := by
  refine .inr ⟨?_,?_⟩
  · obtain ⟨r,e⟩ := coord s (start n)
    exact ⟨Fin.castAdd _ (Fin.natAdd 1 (start n)),by simp [transferPack,e,edge]⟩
  · rw [trTag]
    exact ⟨rfl,z,a,i,hz,s,HEq.rfl⟩

theorem transferInv {z : Space A I n} {a y} (tr : transfer m z a y) :
    (∃ w b r, z = .inl w ∧ a = Sum.inl ∘ b ∧ y = Sum.inl ∘ r ∧ transfer m w b r) ∨
    (m = n ∧ ∃ w i, z = .inl w ∧ Node m w ∧
      Set.range a = Set.range (edge i : Fin (width n) → Space A I n) ∧ y = fun _ => z) := by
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

theorem definedInv {z : Space A I n} {a y} (tr : DefinedTransfer m z a y) :
    ∃ w b r, z = .inl w ∧ a = Sum.inl ∘ b ∧ y = Sum.inl ∘ r ∧ DefinedTransfer m w b r := by
  rcases transferInv tr.1 with ⟨w,b,r,rfl,rfl,rfl,h⟩|⟨_,_,_,_,_,_,e⟩
  · refine ⟨w,b,r,rfl,rfl,rfl,h,?_⟩
    rintro rfl
    exact tr.2 rfl
  · exact (tr.2 e).elim

private theorem listed {a : Fin (width m) → A} {t : A} (s : MapClause.Listed m a t) :
    MapClause.Listed m (Sum.inl ∘ a : Fin (width m) → Space A I n) (.inl t) :=
  ⟨(rowOld (fun _ => a) _ _).mpr s.1,
    fun i => (vert _ _).mpr (.inl ⟨_,rfl,s.2.1 i⟩), Sum.inl_injective.comp s.2.2⟩

omit [lang.Structure A] P [NeZero n] in
private theorem comp_inj {α β γ : Type} {a b : α → β}
    (e : (Sum.inl ∘ a : α → β ⊕ γ) = Sum.inl ∘ b) : a = b :=
  funext fun i => Sum.inl.inj (congrFun e i)

omit [lang.Structure A] P in
private theorem notOld (a : Fin k → A) (i : I) :
    Set.range (Sum.inl ∘ a : Fin k → Space A I n) ≠
      Set.range (edge i : Fin (width n) → Space A I n) := by
  intro eq
  obtain ⟨j,e⟩ := eq.ge (Set.mem_range_self (start n))
  cases e

theorem maps (L : MapLaws m A) : MapLaws m (Space A I n) := by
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
        ⟨rowNew (fun _ => sa),?_,Preimages.inj_range (edge_inj i) sa⟩,.inl rfl⟩
      intro j
      obtain ⟨k,hk⟩ := coord sa j
      exact (vert _ _).mpr (.inr ⟨rfl,i,k,hk⟩)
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
    rcases rowInv ha with ⟨b,u,v,ea,rfl,ev,r⟩|⟨e,i,s,_⟩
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
    Below (.inl a : Space A I n) (.inl b) ↔ Below a b := by simp [lt]

private theorem setWeight_inv {l : ℕ} {a b : Fin l → A} {u : Space A I n}
    (s : SetWeight k (Set.range (Sum.inl ∘ a) ∪ Set.range (Sum.inl ∘ b)) u) :
    ∃ x, u = .inl x ∧ SetWeight k (Set.range a ∪ Set.range b) x := by
  let S := Set.range a ∪ Set.range b
  let T : Set (Space A I n) := Set.range (Sum.inl ∘ a) ∪ Set.range (Sum.inl ∘ b)
  have mem (x : A) : (.inl x : Space A I n) ∈ T ↔ x ∈ S := by
    simp [T,S,Set.mem_range]
  have up (x : A) (hx : x ∈ weightValues k S) :
      (.inl x : Space A I n) ∈ weightValues k T := by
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

theorem mapWeights (L : MapWeightLaws m A) : MapWeightLaws m (Space A I n) := by
  intro z a b y r f g u v hu hv
  obtain ⟨x,a',y',rfl,rfl,rfl,f'⟩ := definedInv f
  obtain ⟨w,b',r',e,rfl,rfl,g'⟩ := definedInv g
  cases e
  obtain ⟨s,rfl,hs⟩ := setWeight_inv hu
  obtain ⟨t,rfl,ht⟩ := setWeight_inv hv
  exact fun l => L _ _ _ _ _ f' g' s t hs ht ((belowOld _ _).mp l)

private theorem row_out {a : Family m (width m) A} {u v : Space A I n}
    (r : Row m (fun i => Sum.inl ∘ a i) u v) : ∃ x y, u = .inl x ∧ v = .inl y := by
  rcases rowInv r with ⟨_,x,y,_,ex,ey,_⟩|⟨_,i,s,_⟩
  · exact ⟨x,y,ex,ey⟩
  · exact (notOld _ _ (s 0)).elim

theorem blocks (L : MapBlockLaws m A) : MapBlockLaws m (Space A I n) := by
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
theorem laws : FiniteLaws (n+1) (Space A I n) MapBlockLaws :=
  ⟨order,nodes,weights,typing,tables,fun i _ hi => maps (P.laws.maps i hi),
    fun i _ hi => mapWeights (P.laws.mapWeights i hi),fun i _ hi => blocks (P.laws.blocks i hi)⟩

def root (A I : Type) (n : ℕ) : Set (Space A I n) := Set.range Sum.inl

theorem closed {S : Set (Space A I n)} (sub : root A I n ⊆ S) : ClosedThrough (n+1) S := by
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

theorem retained (keep : ∀ x : A, Retained (n+1) x) (x : Space A I n) :
    Retained (n+1) x := by
  cases x with
  | inl a =>
    rcases keep a with o|⟨i,hi,h⟩|⟨i,hi,h⟩
    · exact .inl ((ord _).mpr ⟨_,rfl,o⟩)
    · exact .inr (.inl ⟨_,hi,(nd _ _).mpr ⟨_,rfl,h⟩⟩)
    · exact .inr (.inr ⟨_,hi,(vert _ _).mpr (.inl ⟨_,rfl,h⟩)⟩)
  | inr p =>
    exact .inr (.inr ⟨n-1,by omega,(vert _ _).mpr (.inr ⟨rfl,p.1,p.2,rfl⟩)⟩)

variable {M : Type} [lang.Structure M]

/-- Use the old carrier as root. The heavy cross-weight belongs to
the base already, so this extension adds no order elements. -/
theorem realize [Finite A] [Finite I] (dst : Laws M) (keep : ∀ x : A, Retained (n+1) x)
    {f : A → M} (hf : (Restriction.diagram (n+1) (id : A → A)).Matches f) :
    ∃ g : Space A I n → M, (Restriction.diagram (n+1) (id : Space A I n → Space A I n)).Matches g ∧
      ∀ x : A, g (.inl x) = f x := by
  have oldMatch : (Restriction.diagram (n+1) (Sum.inl : A → Space A I n)).Matches f := by
    refine ⟨hf.1,fun s a => (hf.2 s a).trans (old _ a).symm⟩
  refine dst.extend_many_same_order_along (Nat.succ_pos n) laws (retained keep)
    Sum.inl_injective (closed Set.Subset.rfl) ?_ oldMatch
  intro x hx
  obtain ⟨a,rfl,_⟩ := (ord _).mp hx
  exact ⟨_,rfl⟩

/-- Isolation is relative to S. The new edge is disjoint from S, every
pair to a selected vertex has the prescribed high weight, and all
selected nodes acting at this transition return the undefined tuple. -/
structure Isolated (dst : Laws M) (n : ℕ) [NeZero n] (S : Set M) (d : M)
    (a : Fin (width n) → M) : Prop where
  above : Below (dst.order.value n) d
  listed : MapClause.Listed n a (dst.order.value 1)
  fresh : Disjoint (Set.range a) S
  cross : ∀ x ∈ S, Vertex (n-1) x → ∀ j, Weight (n-1) x (a j) d
  undefined : ∀ z ∈ S, Node n z → transfer n z a (fun _ => z)

private theorem family_of_match (dst : Laws M) {S : Set M} (d : M)
    (above : Below (dst.order.value n) d)
    {g : Space A I n → M}
    (mg : (Restriction.diagram (n+1) (id : Space A I n → Space A I n)).Matches g)
    (high : g (.inl P.high) = d) (one : g (.inl P.one) = dst.order.value 1)
    (ve : ∀ x ∈ S, Vertex (n-1) x → ∃ b : A, g (.inl b) = x ∧ Vertex (n-1) b)
    (no : ∀ z ∈ S, Node n z → ∃ w : A, g (.inl w) = z ∧ Node n w) :
    (∀ i : I, Isolated dst n S d (g ∘ edge i)) ∧
      ∀ i j : I, i ≠ j → ∀ p q, Weight (n-1) (g (edge i p)) (g (edge j q)) d := by
  have eq := Restriction.eq_diagram (h := n+1) rfl mg
  have wgt (x y : Space A I n) (hw : Weight (n-1) x y (.inl P.high)) :
      Weight (n-1) (g x) (g y) d := by
    rw [← high]
    refine ((Restriction.weight_iff (n+1) g (n-1) x y (.inl P.high)).mp ?_).2
    rw [← eq]
    exact (Restriction.weight_iff (n+1) id _ _ _ _).mpr ⟨by omega,hw⟩
  constructor
  · intro i
    have edgeAt : MapClause.EdgeAt n (g ∘ edge i) (dst.order.value 1) := by
      rw [← one]
      apply (Restriction.edge_iff (Nat.le_succ n) g (edge i) _).mp
      rw [← eq]
      exact (Restriction.edge_iff (Nat.le_succ n) id _ _).mpr (rowNew (i := i) fun _ => rfl)
    have ty := dst.typing n _ _ _ edgeAt
    have vertices : ∀ j, Vertex (n-1) ((g ∘ edge i) j) := ty.vertex 0
    refine ⟨above,⟨edgeAt,vertices,mg.1.comp (edge_inj _)⟩,?_,?_,?_⟩
    · apply Set.disjoint_left.mpr
      rintro _ ⟨j,rfl⟩ mem
      obtain ⟨a,e,_⟩ := ve _ mem (vertices j)
      cases mg.1 e
    · intro x mem hx j
      obtain ⟨a,rfl,h⟩ := ve _ mem hx
      exact wgt _ _ ((wt _ _ _ _).mpr (.inr ⟨rfl,⟨h,trivial,(by simp [edge]),.inr rfl⟩,rfl⟩))
    · intro z mem hz
      obtain ⟨w,rfl,hw⟩ := no z mem hz
      have tr : (letI := (Restriction.diagram (n+1) g).model
                 transfer n (.inl w) (edge i) (fun _ => .inl w)) := by
        rw [← eq]
        exact (Restriction.transfer_iff _ id _ _ _ _).mpr
          ⟨Nat.lt_succ_self _,transferNew (i := i) hw rfl⟩
      exact ((Restriction.transfer_iff _ g _ _ _ _).mp tr).2
  · intro i j ne p q
    refine wgt _ _ ((wt _ _ _ _).mpr (.inr ⟨rfl,⟨trivial,trivial,?_,.inl rfl⟩,?_⟩))
    · exact fun e => ne (Prod.mk.inj (Sum.inr.inj e)).1
    · simp [value,edge,ne]

open FiniteClosure

/-- S5 supplies arbitrarily many disjoint singleton blocks over any
finite parameter set. The same high weight separates the blocks from
each other and from the old vertices. -/
theorem family (dst : Laws M) (n : ℕ) [NeZero n] {S : Set M} (fin : S.Finite)
    (d : M) (above : Below (dst.order.value n) d) (I : Type) [Finite I] :
    ∃ a : I → Fin (width n) → M, Function.Injective (Function.uncurry a) ∧
      (∀ i, Isolated dst n S d (a i)) ∧
      ∀ i j, i ≠ j → ∀ p q, Weight (n-1) (a i p) (a j q) d := by
  let l := dst.toLocalLaws
  let T := insert d (S ∩ {x | Retained (n+1) x})
  let D := carrier (n+1) T
  have ft : T.Finite := (fin.inter_of_left _).insert _
  have keep : ∀ x ∈ T, Retained (n+1) x := by
    rintro _ (rfl|⟨_,h⟩)
    · exact .inl (l.order.typed _ _ above).2
    · exact h
  have c : ClosedThrough (n+1) D := carrier_closed l _ _
  let _ : Finite D := (carrier_finite l (n+1) ft).to_subtype
  let f : D → M := Subtype.val
  let _ := (Restriction.diagram (n+1) f).model
  let w : D := ⟨d,subset_carrier _ T (Set.mem_insert _ _)⟩
  let t (i : ℕ) (hi : i ≤ n+1) : D :=
    ⟨l.order.value i,c.threshold i hi _ (l.order.threshold_value i)⟩
  have tht (i) (hi : i ≤ n+1) : Threshold i (t i hi) :=
    (Restriction.threshold_iff _ f _ _).mpr ⟨hi,l.order.threshold_value i⟩
  let B : Base D n := {
    laws := Restriction.of_closed dst c
    lo := t 0 (by omega)
    one := t 1 (by omega)
    high := w
    zero := tht 0 (by omega)
    first := tht 1 (by omega)
    lt := (Restriction.below_iff _ f _ _).mpr
      (dst.order.trans _ _ _ (dst.order.value_lt (NeZero.pos n)) above)
    gap := ⟨t n (Nat.le_succ _),tht n (Nat.le_succ _),(Restriction.below_iff _ f _ _).mpr above⟩ }
  have kr (x : D) : Retained (n+1) x :=
    (Restriction.retained_iff _ f _).mpr (carrier_retained l keep _ x.property)
  have mf : (Restriction.diagram (n+1) (id : D → D)).Matches f := by
    refine ⟨Subtype.val_injective,fun s a => ?_⟩
    exact ((Restriction.rel_iff (n+1) f s.val.2 a).trans (and_iff_right s.property)).symm
  obtain ⟨g,mg,old⟩ := realize (P := B) (I := I) dst kr mf
  refine ⟨fun i => g ∘ edge i,fun _ _ h => Sum.inr.inj (mg.1 h),?_⟩
  refine family_of_match (P := B) dst d above mg (old _) (old _) ?_ ?_
  · intro x hx vx
    have le : n-1 < n+1 := by omega
    let a : D := ⟨x,subset_carrier _ T (.inr ⟨hx,.inr (.inr ⟨_,le,vx⟩)⟩)⟩
    exact ⟨a,old a,(Restriction.vertex_iff _ f _ a).mpr ⟨le,vx⟩⟩
  · intro z hz nz
    let a : D := ⟨z,subset_carrier _ T (.inr ⟨hz,.inr (.inl ⟨_,Nat.lt_succ_self n,nz⟩)⟩)⟩
    exact ⟨a,old a,(Restriction.node_iff _ f _ a).mpr ⟨Nat.lt_succ_self _,nz⟩⟩

variable {dst : Laws M} {S T : Set M} {d : M} {a : Fin (width n) → M}

theorem exists_isolated (dst : Laws M) (n : ℕ) [NeZero n] (fin : S.Finite)
    (above : Below (dst.order.value n) d) :
    ∃ a, Isolated dst n S d a := by
  obtain ⟨a,_,h,_⟩ := family dst n fin d above Unit
  exact ⟨_,h ()⟩

namespace Isolated

variable (h : Isolated dst n S d a)

include h

theorem mono (sub : T ⊆ S) : Isolated dst n T d a :=
  ⟨h.above,h.listed,h.fresh.mono_right sub,fun x hx => h.cross x (sub hx),
    fun z hz => h.undefined z (sub hz)⟩

theorem light : LightSet (n-1) (Set.range a) := by
  apply (dst.weights.light_range_iff dst.order h.listed.2.2 h.listed.2.1).mpr
  intro i j ne
  exact (dst.typing n _ _ _ h.listed.1).light _ (dst.order.threshold_value 0)
    0 i 0 j (h.listed.2.2.ne ne)

theorem not_low : ¬ Threshold 0 d := by
  intro low
  have l := dst.order.trans _ _ _ (dst.order.value_lt (NeZero.pos n)) h.above
  rw [(dst.order.threshold_iff 0 _).mp low] at l
  exact dst.order.irrefl _ l

/-- A light set of vertices meeting this component avoids all the
parameters, even if other vertices are present. -/
theorem separated (vert : ∀ x ∈ T, Vertex (n-1) x) (lt : LightSet (n-1) T)
    (meet : ∃ j, a j ∈ T) : Disjoint T S := by
  obtain ⟨j,hj⟩ := meet
  exact Set.disjoint_left.mpr fun x hx hs =>
    h.not_low (lt _ hx _ hj _ (h.cross x hs (vert x hx) j))

theorem no_defined {z : M} (mem : z ∈ S) (hz : Node n z)
    (y : Fin (width (n+1)) → M) : ¬ DefinedTransfer n z a y := by
  intro tr
  obtain ⟨τ,e⟩ := (dst.maps n).unique _ _ _ _ (h.undefined z mem hz) tr.1
  exact tr.2 e

variable [DecidableEq M]

theorem support_card : (univ.image a).card = width n := by
  rw [card_image_of_injective _ h.listed.2.2,card_univ,Fintype.card_fin]

/-- On the support of this edge, the entire block is a singleton. -/
theorem singleton :
    edgesOn dst.toLocalLaws n (univ.image a) = {univ.image a} := by
  ext B
  rw [mem_singleton]
  constructor
  · intro hb
    exact eq_of_subset_of_card_le ((mem_edgesOn dst.toLocalLaws).mp hb).1
      (by rw [h.support_card,edge_width dst.toLocalLaws hb])
  · rintro rfl
    exact (mem_edgesOn _).mpr ⟨Subset.rfl,a,h.listed.1,rfl⟩

/-- Adding this support changes the induced edge set by exactly one
point. In particular no mixed edge appears. -/
theorem edges_union (U : Finset M) (sub : (U : Set M) ⊆ S) :
    edgesOn dst.toLocalLaws n (U ∪ univ.image a) =
      insert (univ.image a) (edgesOn dst.toLocalLaws n U) := by
  ext B
  rw [mem_insert]
  constructor
  · intro hb
    obtain ⟨le,b,eb,rfl⟩ := (mem_edgesOn _).mp hb
    by_cases hs : univ.image b ⊆ U
    · exact .inr ((mem_edgesOn _).mpr ⟨hs,b,eb,rfl⟩)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hs
    have fresh := (mem_union.mp (le hx)).resolve_left hx'
    obtain ⟨j,_,rfl⟩ := mem_image.mp fresh
    have ty := dst.typing n _ _ _ eb
    have vert : ∀ x ∈ Set.range b, Vertex (n-1) x :=
      Set.forall_mem_range.mpr (ty.vertex 0)
    have light : LightSet (n-1) (Set.range b) := by
      apply (dst.weights.light_iff_pairs dst.order vert).mpr
      rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ ne
      exact ty.light _ (dst.order.threshold_value 0) 0 i 0 k ne
    have sep := h.separated vert light ⟨j,by rw [← Survival.range_image]; exact hx⟩
    have small : univ.image b ⊆ univ.image a := by
      intro x hxb
      apply (mem_union.mp (le hxb)).resolve_left
      exact fun hxU => Set.disjoint_left.mp sep
        (by rw [← Survival.range_image]; exact hxb) (sub hxU)
    exact .inl (eq_of_subset_of_card_le small (by rw [h.support_card,edge_width _ hb]))
  · rintro (rfl|hb)
    · exact (mem_edgesOn _).mpr ⟨subset_union_right,a,h.listed.1,rfl⟩
    obtain ⟨ss,edge⟩ := (mem_edgesOn _).mp hb
    exact (mem_edgesOn _).mpr ⟨ss.trans subset_union_left,edge⟩

theorem no_moves {z : M} (mem : z ∈ S) (hz : Node n z) (B : Finset M) :
    ¬ Survival.Moves n z (univ.image a) B := by
  intro move
  obtain ⟨b,y,tr,e,rfl⟩ := move
  exact h.no_defined mem hz y
    (Survival.Moves.listed dst ⟨b,y,tr,e,rfl⟩ a y rfl rfl)

theorem empty_step {z : M} (mem : z ∈ S) (hz : Node n z) :
    Survival.Step n z (univ.image a) ∅ := by
  intro x
  constructor
  · simp
  · rintro ⟨b,y,tr,sub,_⟩
    have edge : univ.image b ∈ edgesOn dst.toLocalLaws n (univ.image a) :=
      (mem_edgesOn _).mpr ⟨(Survival.sub_image _).mpr sub,b,(Survival.source dst tr).1,rfl⟩
    rw [h.singleton,mem_singleton] at edge
    exact (h.no_moves mem hz _ ⟨b,y,tr,edge,rfl⟩).elim

/-- Adding the isolated support does not change the domain on the
selected vertex set. Every additional edge is undefined. -/
theorem domain_union {z : M} (mem : z ∈ S) (hz : Node n z) (U : Finset M)
    (sub : (U : Set M) ⊆ S) :
    Survival.domain dst n z (U ∪ univ.image a) = Survival.domain dst n z U := by
  ext B
  simp only [Survival.domain,mem_filter,h.edges_union U sub,mem_insert]
  constructor
  · rintro ⟨e|old,C,m⟩
    · subst B
      exact (h.no_moves mem hz C m).elim
    · exact ⟨old,C,m⟩
  · exact fun m => ⟨.inr m.1,m.2⟩

/-- A dead edge can be adjoined to or removed from the input without
affecting the next vertex set. -/
theorem step_union_iff {z : M} (mem : z ∈ S) (hz : Node n z) (U V : Finset M)
    (sub : (U : Set M) ⊆ S) :
    Survival.Step n z (U ∪ univ.image a) V ↔ Survival.Step n z U V := by
  have support (b y) (tr : DefinedTransfer n z b y) :
      Set.range b ⊆ ((↑(U ∪ univ.image a : Finset M)) : Set M) ↔ Set.range b ⊆ (U : Set M) := by
    rw [← Survival.sub_image,← Survival.sub_image]
    have move : Survival.Moves n z (univ.image b) (univ.image y) := ⟨b,y,tr,rfl,rfl⟩
    refine ⟨fun le => ?_,fun le => le.trans subset_union_left⟩
    have dm := (Survival.mem_domain dst).mpr ⟨le,_,move⟩
    rw [h.domain_union mem hz U sub] at dm
    exact ((Survival.mem_domain dst).mp dm).1
  unfold Survival.Step
  refine forall_congr' fun _ => iff_congr Iff.rfl ?_
  exact exists_congr fun b => exists_congr fun y =>
    and_congr_right fun tr => and_congr (support b y tr) Iff.rfl

end Isolated

/-- Repeat the extension with all previous vertices among the parameters.
This gives a single infinite family with the prescribed separation. -/
theorem sequence (dst : Laws M) (n : ℕ) [NeZero n] (fin : S.Finite)
    (above : Below (dst.order.value n) d) :
    ∃ a : ℕ → Fin (width n) → M, Function.Injective (Function.uncurry a) ∧
      (∀ i, Isolated dst n S d (a i)) ∧
      ∀ i j, i ≠ j → ∀ p q, Weight (n-1) (a i p) (a j q) d := by
  let Sets := {T : Set M // T.Finite}
  choose pick ok using fun t : Sets => exists_isolated dst n t.property above
  let nextSet : Sets → Sets := fun t =>
    ⟨t.val ∪ Set.range (pick t),t.property.union (Set.finite_range _)⟩
  let ts : ℕ → Sets := Nat.rec ⟨S,fin⟩ fun _ t => nextSet t
  have mono : Monotone (fun i => (ts i).val) := monotone_nat_of_le_succ fun _ =>
    Set.subset_union_left
  let a (i : ℕ) := pick (ts i)
  have good (i) : Isolated dst n S d (a i) := (ok (ts i)).mono (mono (Nat.zero_le i))
  have mem (i j : ℕ) (lt : i < j) (p) : a i p ∈ (ts j).val :=
    mono (show i+1 ≤ j from lt) (show a i p ∈ (ts (i+1)).val from .inr (Set.mem_range_self p))
  have sep (i j : ℕ) (lt : i < j) (p q) : Weight (n-1) (a i p) (a j q) d :=
    (ok (ts j)).cross _ (mem i j lt p) ((good i).listed.2.1 p) q
  have cross (i j : ℕ) (ne : i ≠ j) (p q) : Weight (n-1) (a i p) (a j q) d := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact sep i j h p q
    · exact dst.weights.symm _ _ _ _ (sep j i h q p)
  refine ⟨a,?_,good,cross⟩
  rintro ⟨i,p⟩ ⟨j,q⟩ e
  have eq : i = j := by
    by_contra ne
    exact (dst.weights.typed _ _ _ _ (cross i j ne p q)).2.2.1 e
  subst j
  exact congrArg (Prod.mk i) ((good i).listed.2.2 e)

omit [lang.Structure M] in
private theorem supports_inj {a : ℕ → Fin (width n) → M}
    (inj : Function.Injective (Function.uncurry a)) :
    Function.Injective (fun i => Set.range (a i)) := by
  intro i j e
  obtain ⟨p,hp⟩ := (show Set.range (a i) = Set.range (a j) from e).le
    (Set.mem_range_self (start n))
  have pair : (j,p) = (i,start n) := inj hp
  exact (congrArg Prod.fst pair).symm

/-- Infinitely many distinct supports, counting each edge only once. -/
theorem infinite_isolated (dst : Laws M) (n : ℕ) [NeZero n] (fin : S.Finite)
    (above : Below (dst.order.value n) d) :
    Set.Infinite {U : Set M | ∃ a, Isolated dst n S d a ∧ Set.range a = U} := by
  obtain ⟨a,inj,good,_⟩ := sequence dst n fin above
  apply (Set.infinite_range_of_injective (supports_inj inj)).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨a i,good i,rfl⟩

/-- The fiber of the undefined value is infinite for every selector. -/
theorem infinite_undefined (dst : Laws M) (n : ℕ) [NeZero n] (z : M) (hz : Node n z) :
    Set.Infinite {U : Set M | ∃ a, MapClause.Listed n a (dst.order.value 1) ∧
      transfer n z a (fun _ => z) ∧ Set.range a = U} := by
  apply (infinite_isolated dst n (Set.finite_singleton z)
    (dst.order.value_lt (Nat.lt_succ_self n))).mono
  rintro _ ⟨a,h,rfl⟩
  exact ⟨a,h.listed,h.undefined _ rfl hz,rfl⟩

/-- The index i in the vertex sort denotes mathematical level i+1. -/
theorem infinite_vertices (dst : Laws M) (i : ℕ) : Set.Infinite {x : M | Vertex i x} := by
  intro fin
  obtain ⟨a,h⟩ := exists_isolated dst (i+1) fin (dst.order.value_lt (Nat.lt_succ_self _))
  let j := start (i+1)
  exact Set.disjoint_left.mp h.fresh (Set.mem_range_self j) (h.listed.2.1 j)

theorem infinite_vertex_sort (dst : Laws M) (i : ℕ) : Infinite {x : M // Vertex i x} :=
  (infinite_vertices dst i).to_subtype

/-- A version in the edge language of the survival argument. These
singleton blocks die at the specified map. Their union with the finite
parameters introduces no additional edges. -/
theorem infinite_singletons [DecidableEq M] (dst : Laws M) (n : ℕ) [NeZero n]
    (z : M) (hz : Node n z) (U : Finset M) :
    Set.Infinite {B : Finset M |
      Disjoint B U ∧ B.card = width n ∧ LightSet (n-1) (B : Set M) ∧
      edgesOn dst.toLocalLaws n B = {B} ∧
      edgesOn dst.toLocalLaws n (U ∪ B) = insert B (edgesOn dst.toLocalLaws n U) ∧
      Survival.domain dst n z (U ∪ B) = Survival.domain dst n z U ∧
      (∀ V, Survival.Step n z (U ∪ B) V ↔ Survival.Step n z U V) ∧
      Survival.Step n z B ∅ ∧ ∀ C, ¬ Survival.Moves n z B C} := by
  obtain ⟨a,inj,good,_⟩ := sequence dst n (U.finite_toSet.insert z)
    (dst.order.value_lt (Nat.lt_succ_self _))
  have ie : Function.Injective (fun i => univ.image (a i)) := by
    intro i j e
    change univ.image (a i) = univ.image (a j) at e
    apply supports_inj inj
    change Set.range (a i) = Set.range (a j)
    rw [← Survival.range_image,← Survival.range_image,e]
  apply (Set.infinite_range_of_injective ie).mono
  rintro _ ⟨i,rfl⟩
  have h := good i
  have sub : (U : Set M) ⊆ insert z (U : Set M) := Set.subset_insert z _
  refine ⟨?_,h.support_card,?_,h.singleton,h.edges_union U sub,
    h.domain_union (Set.mem_insert _ _) hz U sub,
    fun V => h.step_union_iff (Set.mem_insert _ _) hz U V sub,
    h.empty_step (Set.mem_insert _ _) hz,h.no_moves (Set.mem_insert _ _) hz⟩
  · rw [← Finset.disjoint_coe,Survival.range_image]
    exact h.fresh.mono_right sub
  · rw [Survival.range_image]
    exact h.light

end VCSimpler.FO.Auxiliary.Blank
