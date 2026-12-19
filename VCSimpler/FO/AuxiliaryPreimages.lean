module

public import VCSimpler.FO.AuxiliaryOnePoint
public import VCSimpler.FO.AuxiliaryDecodeBlock
public import VCSimpler.FO.AuxiliarySurvival

/-! # Disjoint preimages of an edge

Keep the old vertices at the target level only. Each fresh component is
one light edge, with weight t_(n+1) between components. All of them go
to the same edge at the chosen node and are undefined at other nodes.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Preimages

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset UnsignedCode
open UnsignedCode.ForRule (pack tableSymbol)

variable {A I : Type} {n k m : ℕ}

def start (n : ℕ) [NeZero n] : Fin (width n) :=
  ⟨0, Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)⟩

abbrev Space (A I : Type) (n : ℕ) := A ⊕ (I × Fin (width n))

def edge (i : I) (j : Fin (width n)) : Space A I n := .inr (i,j)

theorem edge_inj (i : I) : Function.Injective (edge i : Fin (width n) → Space A I n) :=
  fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2

variable [lang.Structure A] [NeZero n]

/-- The base has no source vertices. It may contain other selectors. -/
class Base (A : Type) [lang.Structure A] (n : ℕ) [NeZero n] where
  laws : FiniteLaws (n+1) A MapBlockLaws
  only : ∀ i (x : A), Vertex i x → i = n
  z : A
  node : Node n z
  lo : A
  one : A
  high : A
  zero : Threshold 0 lo
  first : Threshold 1 one
  last : Threshold (n+1) high
  lt : Below lo high
  b : Fin (width (n+1)) → A
  listed : MapClause.Listed (n+1) b one
  light : ∀ i j, b i ≠ b j → Weight n (b i) (b j) lo
  read : ∀ a : Family (n+1) (width (n+1)) A,
    (∀ i, Set.range (a i) = Set.range b) → ∀ u v, Row (n+1) a u v ↔ u = one ∧ v = one

variable [P : Base A n]

noncomputable def score (P : Base A n) (i j : I) : A := by
  classical
  exact if i = j then P.lo else P.high

def Source (a : Fin (width n) → Space A I n) (i : I) :=
  Set.range a = Set.range (edge i : Fin (width n) → Space A I n)

def Target (P : Base A n) (y : Fin (width (n+1)) → Space A I n) :=
  Set.range y = Set.range (Sum.inl ∘ P.b : Fin (width (n+1)) → Space A I n)

def Output (P : Base A n) (z : A) (y : Fin (width (n+1)) → Space A I n) :=
  (z = P.z ∧ Target P y) ∨ (z ≠ P.z ∧ y = fun _ => .inl z)

inductive Tag
  | vert (i : ℕ) | wt (i : ℕ) | tab (i : ℕ) | tr (i : ℕ) | other

def levelTag (i : ℕ) : UnsignedCode.Level → Tag
  | .vertices => .vert i
  | .weight => .wt i
  | .table => .tab (i+1)
  | _ => .other

def tag : UnsignedCode.Symbol → Tag
  | ⟨0, _⟩ => .other
  | ⟨1, s⟩ => levelTag 0 s
  | ⟨i+2, .inl s⟩ => levelTag (i+1) s
  | ⟨_+2, .inr .parent⟩ => .other
  | ⟨i+2, .inr .transport⟩ => .tr (i+1)

def extra (P : Base A n) (v : Fin k → Space A I n) : Tag → Prop
  | .vert m => m = n-1 ∧ ∃ i j, HEq v ![(edge i j : Space A I n)]
  | .wt m => m = n-1 ∧ ∃ i j r s, (i,j) ≠ (r,s) ∧
      HEq v ![edge i j, edge r s, (.inl (score P i r) : Space A I n)]
  | .tab m => m = n ∧ ∃ (a : Family n (width n) (Space A I n)) (i : I),
      (∀ j, Source (a j) i) ∧ HEq v (pack .factorial a (.inl P.one) (.inl P.one))
  | .tr m => m = n ∧ ∃ (z : A) (a : Fin (width n) → Space A I n),
      ∃ (y : Fin (width (n+1)) → Space A I n), ∃ i,
      Node n z ∧ Source a i ∧ Output P z y ∧ HEq v (transferPack n (.inl z) a y)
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
      i = n-1 ∧ ∃ j r k s, (j,r) ≠ (k,s) ∧ x = edge j r ∧ y = edge k s ∧
        u = .inl (score P j k) := by
  have ht : tag (weightSymbol i).val = .wt i := by cases i <;> rfl
  constructor
  · rintro (⟨a,e,h⟩ | ⟨_,h⟩)
    · refine .inl ⟨a 0,a 1,a 2,congrFun e 0,congrFun e 1,congrFun e 2,?_⟩
      unfold Weight
      rwa [show ![a 0,a 1,a 2] = a by funext j; fin_cases j <;> rfl]
    · rw [ht] at h
      obtain ⟨e,j,r,k,s,ne,eq⟩ := h
      have b := eq_of_heq eq
      exact .inr ⟨e,j,r,k,s,ne,congrFun b 0,congrFun b 1,congrFun b 2⟩
  · rintro (⟨a,b,t,rfl,rfl,rfl,h⟩ | ⟨e,j,r,k,s,ne,rfl,rfl,rfl⟩)
    · exact .inl ⟨![a,b,t], by funext j; fin_cases j <;> rfl, h⟩
    · refine .inr ⟨⟨0,rfl⟩,?_⟩
      rw [ht]
      exact ⟨e,j,r,k,s,ne,HEq.rfl⟩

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

theorem weights : WeightLaws (Space A I n) := by
  classical
  have w := P.laws.weights
  have o := P.laws.order
  have nz := NeZero.ne n
  constructor
  · simp only [vert,wt]
    rintro i _ _ (⟨x,rfl,hx⟩|⟨e,j,r,rfl⟩) (⟨y,rfl,hy⟩|⟨g,k,s,rfl⟩) ne
    · obtain ⟨t,ht⟩ := w.total _ _ _ hx hy (fun e => ne (congrArg Sum.inl e))
      exact ⟨_,.inl ⟨_,_,_,rfl,rfl,rfl,ht⟩⟩
    · have := P.only _ _ hx; omega
    · have := P.only _ _ hy; omega
    · exact ⟨_,.inr ⟨e,j,r,k,s,fun h => ne (congrArg Sum.inr h),rfl,rfl,rfl⟩⟩
  · simp only [wt,vert,ord]
    rintro i _ _ _ (⟨x,y,t,rfl,rfl,rfl,h⟩|⟨rfl,j,r,k,s,ne,rfl,rfl,rfl⟩)
    · simpa [edge] using w.typed _ _ _ _ h
    · refine ⟨.inr ⟨rfl,_,_,rfl⟩,.inr ⟨rfl,_,_,rfl⟩,fun e => ne (Sum.inr.inj e),_,rfl,?_⟩
      unfold score
      split
      · exact o.threshold_mem _ _ P.zero
      · exact o.threshold_mem _ _ P.last
  · simp only [wt]
    rintro i _ _ _ (⟨x,y,t,rfl,rfl,rfl,h⟩|⟨rfl,j,r,k,s,ne,rfl,rfl,rfl⟩)
    · exact .inl ⟨_,_,_,rfl,rfl,rfl,w.symm _ _ _ _ h⟩
    · exact .inr ⟨rfl,k,s,j,r,Ne.symm ne,rfl,rfl,by simp [score,eq_comm]⟩
  · simp only [wt]
    rintro i _ _ _ _ (⟨x,y,t,rfl,rfl,rfl,h⟩|⟨rfl,j,r,k,s,ne,rfl,rfl,rfl⟩)
    · simp [edge]
      rintro v rfl hv
      exact congrArg Sum.inl (w.unique _ _ _ _ _ h hv)
    · simp [edge]; exact fun _ e => e.symm
  · simp only [wt,th,lt]
    rintro i _ _ _ (⟨x,y,t,rfl,rfl,rfl,h⟩|⟨rfl,j,r,k,s,ne,rfl,rfl,rfl⟩)
    · rcases w.gap _ _ _ _ h with low|⟨a,ha,l⟩
      · exact .inl ⟨_,rfl,low⟩
      · exact .inr ⟨_,⟨_,rfl,ha⟩,_,_,rfl,rfl,l⟩
    · rw [show n-1+1=n by omega]
      unfold score
      split
      · exact .inl ⟨_,rfl,P.zero⟩
      · obtain ⟨a,ha,_⟩ := o.singleton n (by omega)
        exact .inr ⟨_,⟨_,rfl,ha⟩,_,_,rfl,rfl,o.increasing n (by omega) _ _ ha P.last⟩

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

include P in
theorem onlyRow {a : Family m (width m) A} {x y} (r : Row m a x y) : m-1 = n :=
  P.only _ _ ((P.laws.typing m a x y r).vertex 0 (start m))

theorem rowSource (a : Family n (width n) (Space A I n)) (u v) :
    Row n a u v ↔ (∃ i, ∀ r, Source (a r) i) ∧ u = .inl P.one ∧ v = .inl P.one := by
  constructor
  · intro h
    rcases rowInv h with ⟨_,_,_,_,_,_,r⟩|⟨_,i,s,e,f⟩
    · have := onlyRow (P := P) r
      have := NeZero.ne n
      omega
    · exact ⟨⟨i,s⟩,e,f⟩
  · rintro ⟨⟨i,s⟩,rfl,rfl⟩
    exact rowNew s

omit [lang.Structure A] P [NeZero n] in
theorem coord {a : Fin (width n) → Space A I n} {i} (s : Source a i) (j) :
    ∃ r, a j = edge i r := by
  obtain ⟨r,e⟩ := s.le (Set.mem_range_self j)
  exact ⟨r,e.symm⟩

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
      exact (wt _ _ _ _).mpr (.inr ⟨rfl,i,k,i,l,fun h => ne (congrArg Sum.inr h),
        rfl,rfl,by simp [score]⟩)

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

theorem score_low (i j : I) (e : score P i j = P.lo) : i = j := by
  by_contra ne
  have a : P.high = P.lo := by simpa [score,ne] using e
  exact P.laws.order.irrefl _ (a ▸ P.lt : Below P.lo P.lo)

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

theorem tables : TableLaws admitted (Space A I n) := by
  classical
  intro l k nz size x t ht light
  choose u eu hu using fun i => (th _ _).mp (ht i)
  have et : t = Sum.inl ∘ u := funext eu
  subst t
  by_cases e : l = n
  · subst l
    by_cases ex : ∃ a : Lists n k, ∃ i j, readTable x (Sum.inl ∘ u) a i j
    · obtain ⟨a,i,j,h⟩ := ex
      obtain ⟨⟨r,s⟩,_,_⟩ := (rowSource _ _ _).mp h
      let U := univ.image (a 0)
      have inj := Light.injective (weights (P := P)) light
      have iffS (b : Fin (width n) → Fin k) : Source (x ∘ b) r ↔ univ.image b = U := by
        unfold Source
        rw [← show Set.range (x ∘ a 0) = _ from s 0,Set.range_comp,Set.range_comp,
          inj.image_injective.eq_iff,← Survival.range_image,← Survival.range_image]
        exact coe_inj
      have unique (b : Fin (width n) → Fin k) (p : I) (sb : Source (x ∘ b) p) : p = r := by
        by_contra ne
        let d := start n
        obtain ⟨w,hw⟩ := coord sb d
        obtain ⟨v,hv⟩ := coord (s 0) d
        simp only [Function.comp_apply] at hw hv
        have diff : b d ≠ a 0 d := by
          intro eq
          rw [eq,hv] at hw
          exact ne (Prod.mk.inj (Sum.inr.inj hw.symm)).1
        have low := light.2 _ _ diff
        have ez : u 0 = P.lo := (P.laws.order.singleton 0 (Nat.zero_le _)).unique (hu 0) P.zero
        rw [hw,hv,Function.comp_apply,ez] at low
        simp [wt,edge] at low
        exact ne (score_low p r low.2.symm)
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
      simp only [readTable,rowSource,Function.comp_apply,Sum.inl.injEq,one]
      exact and_congr (⟨fun ⟨p,hp⟩ i => (iffS _).mp (unique _ p (hp 0) ▸ hp i),
        fun h => ⟨r,fun i => (iffS _).mpr (h i)⟩⟩) Iff.rfl
    · exact emptyTable fun a i j h => ex ⟨a,i,j,h⟩
  · have left (i) : ∃ a : A, x i = .inl a := by
      rcases (vert _ _).mp (light.1 i) with ⟨a,h,_⟩|⟨g,_⟩
      · exact ⟨a,h⟩
      · have := NeZero.ne n; have := NeZero.ne l; omega
    choose b eb using left
    obtain rfl : x = Sum.inl ∘ b := funext eb
    have li : Light (l-1) b (u 0) := by
      constructor
      · intro i; simpa [vert,edge] using light.1 i
      · intro i j ne; simpa [wt,edge] using light.2 i j ne
    have eq : readTable (Sum.inl ∘ b : Fin k → Space A I n) (Sum.inl ∘ u) = readTable b u :=
      funext fun a => funext fun i => funext fun j => propext (rowOld _ _ _)
    rw [eq]
    exact P.laws.tables _ _ size _ _ hu li

omit [lang.Structure A] P [NeZero n] in
theorem inj_range {X : Type} {a b : Fin k → X} (ia : Function.Injective a)
    (same : Set.range b = Set.range a) : Function.Injective b := by
  classical
  have e : univ.image b = univ.image a := by
    apply coe_injective
    rw [Survival.range_image,Survival.range_image,same]
  obtain ⟨σ,rfl⟩ := Survival.perm_of_image ia e
  exact fun i j h => by
    obtain ⟨p,rfl⟩ := σ.surjective i
    obtain ⟨q,rfl⟩ := σ.surjective j
    exact congrArg σ (ia h)

theorem transfer_level {z : Space A I n} {a y} (hm : m < n+1)
    (tr : transfer m z a y) : m = n := by
  rcases tr with ⟨v,_,h⟩|⟨_,h⟩
  · obtain ⟨_,b,_,_,_,_,_,ha,_⟩ := (P.laws.maps m hm).raw_typed _ h
    have := P.only _ _ (ha.2.1 (start m))
    have := NeZero.ne m
    omega
  · have tg : tag (transferSymbol m).val = .tr m := by
      cases m with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ => rfl
    rw [tg] at h
    exact h.1

theorem trans_iff (z : Space A I n) (a y) :
    transfer n z a y ↔ ∃ w i, z = .inl w ∧ Node n w ∧ Source a i ∧ Output P w y := by
  have tg : tag (transferSymbol n).val = .tr n := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ => rfl
  constructor
  · rintro (⟨v,_,h⟩|⟨_,h⟩)
    · obtain ⟨_,b,_,_,_,_,_,ha,_⟩ := (P.laws.maps n (by omega)).raw_typed _ h
      have := P.only _ _ (ha.2.1 (start n))
      have := NeZero.ne n
      omega
    · rw [tg] at h
      obtain ⟨_,w,c,r,i,hw,s,o,e⟩ := h
      have eq := eq_of_heq e
      have ez : z = .inl w := by
        simpa [transferPack] using congrFun eq (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))
      have ea : a = c := funext fun j => by
        simpa [transferPack] using congrFun eq (Fin.castAdd _ (Fin.natAdd 1 j))
      have ey : y = r := funext fun j => by
        simpa [transferPack] using congrFun eq (Fin.natAdd _ j)
      exact ⟨w,i,ez,hw,ea.symm ▸ s,ey.symm ▸ o⟩
  · rintro ⟨w,i,rfl,hw,s,o⟩
    refine .inr ⟨?_,?_⟩
    · obtain ⟨r,e⟩ := coord s (start n)
      exact ⟨Fin.castAdd _ (Fin.natAdd 1 (start n)),by simp [transferPack,e,edge]⟩
    · rw [tg]
      exact ⟨rfl,w,a,y,i,hw,s,o,HEq.rfl⟩

theorem edge_level {a : Fin (width m) → Space A I n} {t} (hm : m < n+1)
    (h : MapClause.EdgeAt m a t) : m = n := by
  rcases rowInv h with ⟨_,_,_,_,_,_,r⟩|⟨e,_⟩
  · have := onlyRow (P := P) r
    have := NeZero.ne m
    omega
  · exact e

theorem targetRow {y : Family (n+1) (width (n+1)) (Space A I n)} (hy : ∀ r, Target P (y r))
    (u v : Space A I n) : Row (n+1) y u v ↔ u = .inl P.one ∧ v = .inl P.one := by
  have img : ∀ r j, ∃ b : A, y r j = .inl b := by
    intro r j
    obtain ⟨k,e⟩ := (hy r).le (Set.mem_range_self j)
    exact ⟨_,e.symm⟩
  choose b eb using img
  obtain rfl : y = fun i => Sum.inl ∘ b i := funext fun i => funext (eb i)
  have sb (r) : Set.range (b r) = Set.range P.b := by
    apply (Sum.inl_injective (β := I × Fin (width n))).image_injective
    rw [← Set.range_comp,← Set.range_comp]
    exact hy r
  constructor
  · intro h
    rcases rowInv h with ⟨_,x,z,_,rfl,rfl,_⟩|⟨e,_⟩
    · obtain ⟨rfl,rfl⟩ := (P.read _ sb x z).mp ((rowOld b x z).mp h)
      exact ⟨rfl,rfl⟩
    · omega
  · rintro ⟨rfl,rfl⟩
    exact (rowOld _ _ _).mpr ((P.read _ sb _ _).mpr ⟨rfl,rfl⟩)

theorem mapsN : MapLaws n (Space A I n) := by
  classical
  constructor
  · intro z a y tr
    obtain ⟨w,i,rfl,hw,s,out⟩ := (trans_iff _ _ _).mp tr
    refine ⟨.inl P.one,(nd _ _).mpr ⟨_,rfl,hw⟩,(th _ _).mpr ⟨_,rfl,P.first⟩,
      ⟨rowNew (fun _ => s),?_,inj_range (edge_inj i) s⟩,?_⟩
    · intro j
      obtain ⟨k,e⟩ := coord s j
      exact (vert _ _).mpr (.inr ⟨rfl,i,k,e⟩)
    · rcases out with ⟨_,t⟩|⟨_,e⟩
      · refine .inr ⟨(targetRow (y := fun _ => y) (fun _ => t) _ _).mpr ⟨rfl,rfl⟩,?_,
          inj_range (Sum.inl_injective.comp P.listed.2.2) t⟩
        intro j
        obtain ⟨k,e⟩ := t.le (Set.mem_range_self j)
        exact (vert _ _).mpr (.inl ⟨_,e.symm,P.listed.2.1 k⟩)
      · exact .inl e
  · intro z a y tr σ τ
    obtain ⟨w,i,rfl,hw,s,out⟩ := (trans_iff _ _ _).mp tr
    refine (trans_iff _ _ _).mpr ⟨w,i,rfl,hw,?_,?_⟩
    · unfold Source
      rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
      exact s
    · rcases out with ⟨e,t⟩|⟨ne,rfl⟩
      · refine .inl ⟨e,?_⟩
        unfold Target
        rw [Set.range_comp y,Equiv.range_eq_univ,Set.image_univ]
        exact t
      · exact .inr ⟨ne,rfl⟩
  · intro z a y r tr tr'
    obtain ⟨w,_,rfl,_,_,o⟩ := (trans_iff _ _ _).mp tr
    obtain ⟨q,_,e,_,_,p⟩ := (trans_iff _ _ _).mp tr'
    obtain rfl := Sum.inl.inj e
    rcases o with ⟨e,t⟩|⟨ne,rfl⟩ <;> rcases p with ⟨g,u⟩|⟨nn,rfl⟩
    · apply Survival.perm_of_image (inj_range (Sum.inl_injective.comp P.listed.2.2) u)
      apply coe_injective
      rw [Survival.range_image,Survival.range_image]
      exact Eq.trans t (Eq.symm u)
    · exact (nn e).elim
    · exact (ne g).elim
    · exact ⟨Equiv.refl _,rfl⟩
  · rintro z a t ⟨hz,_,ha⟩
    obtain ⟨w,rfl,hw⟩ := (nd _ _).mp hz
    obtain ⟨⟨i,s⟩,_⟩ := (rowSource _ _ _).mp ha
    by_cases e : w = P.z
    · exact ⟨Sum.inl ∘ P.b,(trans_iff _ _ _).mpr ⟨w,i,rfl,hw,s 0,.inl ⟨e,rfl⟩⟩⟩
    · exact ⟨fun _ => .inl w,(trans_iff _ _ _).mpr ⟨w,i,rfl,hw,s 0,.inr ⟨e,rfl⟩⟩⟩

theorem defined {z : Space A I n} {a y} (d : DefinedTransfer n z a y) :
    z = .inl P.z ∧ (∃ i, Source a i) ∧ Target P y := by
  obtain ⟨w,i,rfl,_,s,⟨e,t⟩|⟨_,h⟩⟩ := (trans_iff _ _ _).mp d.1
  · exact ⟨congrArg Sum.inl e,⟨i,s⟩,t⟩
  · exact (d.2 h).elim

theorem mapWeightsN : MapWeightLaws n (Space A I n) := by
  intro z a b y r d e u v hu hv l
  have sub : Set.range y ∪ Set.range r ⊆
      Set.range (Sum.inl ∘ P.b : Fin (width (n+1)) → Space A I n) :=
    Set.union_subset (defined d).2.2.le (defined e).2.2.le
  have low : v = .inl P.lo := by
    rcases hv.1 with t | ⟨x,hx,w,hw,wt'⟩
    · obtain ⟨q,rfl,hq⟩ := (th _ _).mp t
      exact congrArg Sum.inl ((P.laws.order.singleton 0 (Nat.zero_le _)).unique hq P.zero)
    · obtain ⟨i,rfl⟩ := sub hx
      obtain ⟨j,rfl⟩ := sub hw
      have ne := ((weights (P := P)).typed _ _ _ _ wt').2.2.1
      exact (weights (P := P)).unique _ _ _ _ _ wt' ((wt _ _ _ _).mpr
        (.inl ⟨_,_,_,rfl,rfl,rfl,P.light _ _ (fun eq => ne (congrArg Sum.inl eq))⟩))
  apply hu.2 v _ l
  exact .inl ((th _ _).mpr ⟨_,low,P.zero⟩)

omit [lang.Structure A] P [NeZero n] in
private theorem range_eq {X : Type} {f g : Fin k → X} (inj : Function.Injective f)
    (sub : Set.range f ⊆ Set.range g) : Set.range f = Set.range g := by
  choose t ht using (show ∀ i, ∃ j, g j = f i from fun i => sub (Set.mem_range_self i))
  have it : Function.Injective t := fun i j e => inj (by rw [← ht,← ht,e])
  apply Set.Subset.antisymm sub
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := (Finite.injective_iff_bijective.mp it).surjective j
  exact ⟨_,(ht i).symm⟩

theorem blocksN : MapBlockLaws n (Space A I n) := by
  intro z t u a y hu ht tr light
  obtain ⟨rfl,⟨i,si⟩,_⟩ := defined (tr 0)
  obtain ⟨w,rfl,hw⟩ := (th _ _).mp hu
  obtain rfl := (P.laws.order.singleton 0 (Nat.zero_le _)).unique hw P.zero
  have sa (r) : Source (a r) i := by
    obtain ⟨j,s⟩ := (defined (tr r)).2.1
    suffices j = i by rwa [← this]
    by_contra ne
    obtain ⟨l,hl⟩ := coord s (start n)
    obtain ⟨k,hk⟩ := coord si (start n)
    have low := light (r,start n) (0,start n)
    simp only [Function.uncurry,hl,hk] at low
    have e := low (fun eq => ne (Prod.mk.inj (Sum.inr.inj eq)).1)
    simp [wt,edge] at e
    exact ne (score_low j i e.2.symm)
  have sy (r) : Target P (y r) := (defined (tr r)).2.2
  refine ⟨⟨?_,?_,fun j _ => Eq.trans (sa 0) (Eq.symm (sa j))⟩,?_⟩
  · intro p h
    obtain ⟨⟨j,hj⟩,_⟩ := (rowSource _ _ _).mp h
    exact ⟨fun l => (0,l),(trans_iff _ _ _).mpr
      ⟨_,j,rfl,P.node,hj 0,.inl ⟨rfl,sy 0⟩⟩⟩
  · intro q h
    have ty := typing (P := P) _ _ _ _ h
    choose ts hts using fun j : Fin (n+1+1) =>
      (P.laws.order.singleton j.val (Nat.le_of_lt_succ j.isLt)).exists
    have ts' (j : Fin (n+1+1)) : Threshold j.val (.inl (ts j) : Space A I n) :=
      (th _ _).mpr ⟨_,rfl,hts j⟩
    obtain ⟨j,_,le,tj⟩ := ty.grade
    let r : Fin (n+1+1) := ⟨j,Nat.lt_succ_of_le le⟩
    have e : t = .inl (ts r) := ((order (P := P)).singleton _ le).unique tj (ts' r)
    rw [e] at h
    have inj := ((tables (P := P)).edges (a := fun _ => Family.select y q)
      (t := fun i => .inl (ts i)) ts' ty.vertex (ty.light _ (ts' 0)) (i := r) (j := r) h 0).1
    have sub : Set.range (Family.select y q) ⊆
        Set.range (Sum.inl ∘ P.b : Fin (width (n+1)) → Space A I n) := by
      rintro _ ⟨j,rfl⟩
      exact (sy (q j).1).le (Set.mem_range_self (q j).2)
    exact ⟨fun l => (0,l),(trans_iff _ _ _).mpr
      ⟨_,i,rfl,P.node,si,.inl ⟨rfl,range_eq inj sub⟩⟩⟩
  · intro x v
    rw [rowSource,targetRow (y := Family.pad y) (fun r => sy (Fin.cases 0 id r))]
    exact and_iff_right ⟨i,sa⟩

theorem laws : FiniteLaws (n+1) (Space A I n) MapBlockLaws := by
  refine ⟨order,nodes,weights,typing,tables,?_,?_,?_⟩
  · intro l nz hl
    by_cases eq : l = n
    · subst l; exact mapsN
    constructor
    · exact fun _ _ _ h => (eq (transfer_level hl h)).elim
    · exact fun _ _ _ h => (eq (transfer_level hl h)).elim
    · exact fun _ _ _ _ h => (eq (transfer_level hl h)).elim
    · exact fun _ _ _ h => (eq (edge_level hl h.2.2)).elim
  · intro l nz hl
    by_cases eq : l = n
    · subst l; exact mapWeightsN
    exact fun _ _ _ _ _ h => (eq (transfer_level hl h.1)).elim
  · intro l nz hl
    by_cases eq : l = n
    · subst l; exact blocksN
    exact fun _ _ _ _ _ _ _ h => (eq (transfer_level hl (h 0).1)).elim

def root (A I : Type) (n : ℕ) : Set (Space A I n) := Set.range Sum.inl

theorem closed {S : Set (Space A I n)} (sub : root A I n ⊆ S) : ClosedThrough (n+1) S := by
  constructor
  · intro i _ x _ p h
    obtain ⟨_,b,_,rfl,_⟩ := (par _ _ _).mp h
    exact sub ⟨b,rfl⟩
  · intro m nz hm z _ a _ y tr
    obtain rfl := transfer_level hm tr
    obtain ⟨w,i,_,_,_,o⟩ := (trans_iff _ _ _).mp tr
    rintro _ ⟨j,rfl⟩
    rcases o with ⟨_,t⟩|⟨_,rfl⟩
    · obtain ⟨k,e⟩ := t.le (Set.mem_range_self j)
      exact sub ⟨_,e⟩
    · exact sub ⟨_,rfl⟩
  · intro i _ x h
    obtain ⟨_,rfl,_⟩ := (th _ _).mp h
    exact sub ⟨_,rfl⟩
  · intro i _ x _ y _ u h
    obtain ⟨_,_,_,_,_,rfl,_⟩ := (sim _ _ _ _).mp h
    exact sub ⟨_,rfl⟩
  · intro i _ x _ y _ u h
    rcases (wt _ _ _ _).mp h with ⟨_,_,_,_,_,rfl,_⟩|⟨_,_,_,_,_,_,_,_,rfl⟩ <;>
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

/-- Realize the fresh components by repeated S5. Every subset containing
the base is closed, even partway through the vertices of an edge. -/
theorem realize [Finite A] (dst : Laws M) (keep : ∀ x : A, Retained (n+1) x)
    {f : A → M} (hf : (Restriction.diagram (n+1) (id : A → A)).Matches f)
    (S : Set (Space A I n)) (fin : S.Finite) (sub : root A I n ⊆ S) :
    ∃ g : S → M, (Restriction.diagram (n+1) (Subtype.val : S → Space A I n)).Matches g ∧
      ∀ x : A, g ⟨.inl x,sub ⟨x,rfl⟩⟩ = f x := by
  classical
  let R := root A I n
  suffices go : ∀ T : Finset (Space A I n), ∀ U : Set (Space A I n), U = R ∪ (T : Set _) →
      ∃ g : U → M, (Restriction.diagram (n+1) (Subtype.val : U → Space A I n)).Matches g ∧
        ∀ x : A, ∀ h : (Sum.inl x : Space A I n) ∈ U, g ⟨.inl x,h⟩ = f x by
    obtain ⟨g,mg,ag⟩ := go fin.toFinset S (by
      rw [fin.coe_toFinset,Set.union_eq_self_of_subset_left sub])
    exact ⟨g,mg,fun x => ag x _⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro U e
    simp only [coe_empty,Set.union_empty] at e
    subst U
    have oldMatch : (Restriction.diagram (n+1) (Sum.inl : A → Space A I n)).Matches f := by
      refine ⟨hf.1,fun s a => (hf.2 s a).trans (old _ a).symm⟩
    obtain ⟨g,mg,ag⟩ := Restriction.reindex_match Sum.inl_injective oldMatch
      (g := (Subtype.val : R → Space A I n)) Subtype.val_injective (by
        rw [Subtype.range_val]; exact Set.Subset.rfl)
    exact ⟨g,mg,fun x h => ag _ _ rfl⟩
  | @insert x T _ ih =>
    intro U eq
    let V := R ∪ (T : Set (Space A I n))
    have su : root A I n ⊆ V := Set.subset_union_left
    have e : U = insert x V := by rw [eq,coe_insert,Set.union_insert]
    by_cases hx : x ∈ V
    · rw [Set.insert_eq_of_mem hx] at e
      exact ih U e
    rw [e]
    obtain ⟨g,mg,ag⟩ := ih V rfl
    have fo : ¬ InOrder x := by
      intro h
      obtain ⟨a,rfl,_⟩ := (ord _).mp h
      exact hx (su ⟨a,rfl⟩)
    have fv : V.Finite := (Set.finite_range Sum.inl).union T.finite_toSet
    obtain ⟨g',mg',ag'⟩ := dst.extend_insert (Nat.succ_pos n) laws fv (closed su)
      (closed (su.trans (Set.subset_insert x V))) (fun y _ => retained keep y) hx fo mg
    exact ⟨g',mg',fun a _ => (ag' ⟨_,su ⟨a,rfl⟩⟩).trans (ag a _)⟩

theorem many [Finite A] (dst : Laws M) (keep : ∀ x : A, Retained (n+1) x)
    {f : A → M} (hf : (Restriction.diagram (n+1) (id : A → A)).Matches f)
    (I : Type) [Finite I] :
    ∃ a : I → Fin (width n) → M, Function.Injective (Function.uncurry a) ∧
      ∀ i, DefinedTransfer n (f P.z) (a i) (f ∘ P.b) := by
  let C := Space A I n
  obtain ⟨g,mg,ag⟩ := realize dst keep hf (Set.univ : Set C) Set.finite_univ (Set.subset_univ _)
  let e : C ↪ (Set.univ : Set C) := ⟨fun x => ⟨x,Set.mem_univ _⟩,
    fun _ _ h => congrArg Subtype.val h⟩
  let v := g ∘ e
  have vm : (Restriction.diagram (n+1) (id : C → C)).Matches v := mg.restrict e
  have left (x : A) : v (.inl x) = f x := ag x
  refine ⟨fun i => v ∘ edge i,fun _ _ eq => Sum.inr.inj (vm.1 eq),?_⟩
  intro i
  let b : Fin (width (n+1)) → C := Sum.inl ∘ P.b
  have move : transfer n (.inl P.z : C) (edge i) b :=
    (trans_iff _ _ _).mpr ⟨_,i,rfl,P.node,rfl,.inl ⟨rfl,rfl⟩⟩
  have out := (MapClause.realize_atom n v (.inl P.z) (edge i) b).mp
    ((vm.2 ⟨⟨_,transferSymbol n⟩,(transferSymbol_mem_iff _ n).mpr (Nat.lt_succ_self _)⟩
      (transferPack n (.inl P.z) (edge i) b)).mpr move)
  have eq : v ∘ b = f ∘ P.b := funext fun _ => left _
  rw [eq,left] at out
  refine ⟨out,?_⟩
  intro h
  let j := start (n+1)
  have eb : P.b j = P.z := hf.1 (congrFun h j)
  exact P.laws.order.disjoint (.vertices n) (.nodes n) (by simp) _
    (P.listed.2.1 j) (eb.symm ▸ P.node)

/-- A row made entirely of enumerations of a single edge has grade
and entry one, independently of the individual permutations. -/
theorem diagonal_row (l : LocalLaws M) {b : Fin (width n) → M}
    (hb : MapClause.Listed n b (l.order.value 1)) (a : Family n (width n) M)
    (ha : ∀ i, Set.range (a i) = Set.range b) (u v : M) :
    Row n a u v ↔ u = l.order.value 1 ∧ v = l.order.value 1 := by
  classical
  let U := univ.image b
  have ve : ∀ x ∈ U, Vertex (n-1) x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hb.2.1 i
  have li : LightSet (n-1) (U : Set M) := by
    apply (l.weights.light_iff_pairs l.order ve).mpr
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (l.typing n _ _ _ hb.1).light _ (l.order.threshold_value 0) 0 i 0 j ne
  let D := decodeBlock l n U ve li
  have mem : U ∈ edgesOn l n U := (mem_edgesOn l).mpr ⟨Subset.rfl,b,hb.1,rfl⟩
  obtain ⟨i,hi⟩ := D.edge.surjective ⟨U,mem⟩
  have eq (j) : univ.image (a j) = (D.edge i).val := by
    rw [hi]
    apply coe_injective
    exact (Survival.range_image _).trans ((ha j).trans (Survival.range_image b).symm)
  exact (D.read (fun _ => i) a eq u v).trans (diagonal D.p l.order.value (n := n) i _ _)

private def topOnly (M : Type) [lang.Structure M] (n : ℕ) : Set M :=
  {x | ∀ i, Vertex i x → i = n}

private theorem topClosed (l : LocalLaws M) (n : ℕ) :
    ClosedThrough (n+1) (topOnly M n) := by
  have ord (x : M) (o : InOrder x) : x ∈ topOnly M n := fun i v =>
    (l.order.disjoint .order (.vertices i) (by simp) x o v).elim
  constructor
  · intro i _ x _ p par j v
    exact (l.order.disjoint (.nodes i) (.vertices j) (by simp) p
      (l.nodes.parent_typed _ _ _ par).2 v).elim
  · intro i nz hi z _ a ha y tr
    obtain ⟨_,_,_,input,_⟩ := (l.maps i).typed _ _ _ tr
    have e := ha (Set.mem_range_self (start i)) _ (input.2.1 (start i))
    have := NeZero.ne i
    omega
  · exact fun i _ x h => ord x (l.order.threshold_mem i x h)
  · exact fun _ _ _ _ _ _ x h => ord x (l.nodes.similarity_typed _ _ _ _ h).2.2.2
  · exact fun _ _ _ _ _ _ x h => ord x (l.weights.typed _ _ _ _ h).2.2.2

open FiniteClosure

/-- Any prescribed finite number of disjoint preimages, with the exact
target enumeration. No cofinality or countability is required. -/
theorem preimages (dst : Laws M) (n : ℕ) [NeZero n] (z : M) (hz : Node n z)
    (y : Fin (width (n+1)) → M) (hy : MapClause.Listed (n+1) y (dst.order.value 1))
    (I : Type) [Finite I] :
    ∃ a : I → Fin (width n) → M, Function.Injective (Function.uncurry a) ∧
      ∀ i, DefinedTransfer n z (a i) y := by
  let l := dst.toLocalLaws
  let S := insert z (Set.range y)
  let D := carrier (n+1) S
  have keep : ∀ x ∈ S, Retained (n+1) x := by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact .inr (.inl ⟨n,Nat.lt_succ_self _,hz⟩)
    · exact .inr (.inr ⟨n,Nat.lt_succ_self _,hy.2.1 i⟩)
  have top : D ⊆ topOnly M n := by
    apply carrier_least (topClosed l n)
    rintro _ (rfl|⟨j,rfl⟩) i v
    · exact (l.order.disjoint (.nodes n) (.vertices i) (by simp) _ hz v).elim
    · by_contra ne
      exact l.order.disjoint (.vertices i) (.vertices n) (by simp [ne]) _ v (hy.2.1 j)
  have c : ClosedThrough (n+1) D := carrier_closed l _ _
  let _ : Finite D := (carrier_finite l (n+1) ((Set.finite_range y).insert z)).to_subtype
  let f : D → M := Subtype.val
  let _ := (Restriction.diagram (n+1) f).model
  let w : D := ⟨z,subset_carrier _ S (Set.mem_insert _ _)⟩
  let b : Fin (width (n+1)) → D :=
    fun i => ⟨y i,subset_carrier _ S (.inr (Set.mem_range_self i))⟩
  let t (i : ℕ) (hi : i ≤ n+1) : D :=
    ⟨l.order.value i,c.threshold i hi _ (l.order.threshold_value i)⟩
  have tht (i) (hi : i ≤ n+1) : Threshold i (t i hi) :=
    (Restriction.threshold_iff _ f _ _).mpr ⟨hi,l.order.threshold_value i⟩
  have read (a : Family (n+1) (width (n+1)) D)
      (ha : ∀ i, Set.range (a i) = Set.range b) (u v : D) :
      Row (n+1) a u v ↔ u = t 1 (by omega) ∧ v = t 1 (by omega) := by
    have ea (i) : Set.range (f ∘ a i) = Set.range y := by
      change Set.range (f ∘ a i) = Set.range (f ∘ b)
      rw [Set.range_comp,Set.range_comp,ha i]
    refine ((Restriction.row_iff _ f _ _ _ _).trans (and_iff_right le_rfl)).trans ?_
    have oneEq (x : D) : f x = l.order.value 1 ↔ x = t 1 (by omega) :=
      ⟨fun h => Subtype.ext h, fun e => congrArg f e⟩
    exact (diagonal_row l hy _ ea _ _).trans (and_congr (oneEq u) (oneEq v))
  let P' : Base D n := {
    laws := Restriction.of_closed dst c
    only := fun i x v => top x.property i ((Restriction.vertex_iff _ f _ _).mp v).2
    z := w
    node := (Restriction.node_iff _ f _ _).mpr ⟨Nat.lt_succ_self _,hz⟩
    lo := t 0 (by omega)
    one := t 1 (by omega)
    high := t (n+1) le_rfl
    zero := tht 0 (by omega)
    first := tht 1 (by omega)
    last := tht (n+1) le_rfl
    lt := (Restriction.below_iff _ f _ _).mpr (l.order.value_lt (Nat.zero_lt_succ _))
    b := b
    listed := (Restriction.listed_iff (le_refl (n+1)) Subtype.val_injective _ _).mpr hy
    light := fun i j ne => (Restriction.weight_iff _ f _ _ _ _).mpr
      ⟨Nat.lt_succ_self _,(l.typing (n+1) _ _ _ hy.1).light _ (l.order.threshold_value 0)
        0 i 0 j (fun e => ne (Subtype.ext e))⟩
    read := read }
  have kr (x : D) : Retained (n+1) x :=
    (Restriction.retained_iff _ f _).mpr (carrier_retained l keep _ x.property)
  have mf : (Restriction.diagram (n+1) (id : D → D)).Matches f := by
    refine ⟨Subtype.val_injective,fun s a => ?_⟩
    exact ((Restriction.rel_iff (n+1) f s.val.2 a).trans (and_iff_right s.property)).symm
  exact many (P := P') dst kr mf I

theorem onto (dst : Laws M) :
    ∀ (n : ℕ) [NeZero n] (z : M), Node n z →
      ∀ y, MapClause.Listed (n+1) y (dst.order.value 1) → ∃ a, DefinedTransfer n z a y := by
  intro i nz z hz y hy
  obtain ⟨a,_,move⟩ := preimages dst i z hz y hy Unit
  exact ⟨a (),move ()⟩

/-- The fiber is infinite even after forgetting the ordering of each
source edge. -/
theorem infinite_ranges (dst : Laws M) (n : ℕ) [NeZero n] (z : M) (hz : Node n z)
    (y : Fin (width (n+1)) → M) (hy : MapClause.Listed (n+1) y (dst.order.value 1)) :
    Set.Infinite {S : Set M | ∃ a, DefinedTransfer n z a y ∧ Set.range a = S} := by
  classical
  let F := {S : Set M | ∃ a, DefinedTransfer n z a y ∧ Set.range a = S}
  intro h
  let _ : Fintype F := h.fintype
  obtain ⟨a,inj,move⟩ := preimages dst n z hz y hy (Fin (Fintype.card F + 1))
  let g : Fin (Fintype.card F + 1) → F := fun i => ⟨Set.range (a i),a i,move i,rfl⟩
  have ig : Function.Injective g := by
    intro i j eq
    have same : Set.range (a i) = Set.range (a j) := congrArg Subtype.val eq
    obtain ⟨k,e⟩ := same.le (Set.mem_range_self (start n))
    have pair : (j,k) = (i,start n) := inj e
    exact (congrArg Prod.fst pair).symm
  have bound := Fintype.card_le_of_injective g ig
  rw [Fintype.card_fin] at bound
  exact Nat.not_succ_le_self _ bound

/-- A fresh preimage avoiding any prescribed finite set of vertices. -/
theorem avoiding (dst : Laws M) (n : ℕ) [NeZero n] (z : M) (hz : Node n z)
    (y : Fin (width (n+1)) → M) (hy : MapClause.Listed (n+1) y (dst.order.value 1))
    {S : Set M} (fin : S.Finite) :
    ∃ a, DefinedTransfer n z a y ∧ Disjoint (Set.range a) S := by
  classical
  let _ := fin.fintype
  obtain ⟨a,inj,move⟩ := preimages dst n z hz y hy (Fin (Fintype.card S + 1))
  by_contra no
  have hit (i) : ∃ j, a i j ∈ S := by
    by_contra miss
    refine no ⟨a i,move i,Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨j,rfl⟩ hj
    exact miss ⟨j,hj⟩
  choose j hj using hit
  let g : Fin (Fintype.card S + 1) → S := fun i => ⟨a i (j i),hj i⟩
  have ig : Function.Injective g := by
    intro i k e
    have pair : (i,j i) = (k,j k) := inj (congrArg Subtype.val e)
    exact congrArg Prod.fst pair
  have bound := Fintype.card_le_of_injective g ig
  rw [Fintype.card_fin] at bound
  exact Nat.not_succ_le_self _ bound

end VCSimpler.FO.Auxiliary.Preimages
