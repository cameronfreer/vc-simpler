module

public import VCSimpler.FO.AuxiliaryManyPoints
public import VCSimpler.FO.TriangleElementary
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Basic.Denumerable

/-! # Finite levels of the auxiliary theory

Extend the finite order map before each S5 move. A marked representative
at each retained level recovers the marks from the unmarked diagram.
Elements outside the retained sorts have no incident tuples at this height.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction TriangleGraph

namespace FiniteIso

variable {A B : Type} [lang.Structure A] [lang.Structure B] {h : ℕ}

private theorem extendOrder {α β : Type} [LinearOrder α] [LinearOrder β]
    [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β] [Nonempty β]
    (S : Finset α) (f : S ↪o β) (T : Finset α) :
    ∃ g : (T ∪ S : Finset α) ↪o β, ∀ x : S, ∀ hx, g ⟨x.val,hx⟩ = f x := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union]
    exact ⟨f,fun _ _ => rfl⟩
  | @insert a T _ ih =>
    rw [Finset.insert_union]
    obtain ⟨g,old⟩ := ih
    obtain ⟨k,eq⟩ := Order.exists_orderEmbedding_insert _ g a
    refine ⟨k,fun x _ => ?_⟩
    let y : (T ∪ S : Finset α) := ⟨x.val, Finset.mem_union_right _ x.property⟩
    exact (congrFun eq y).trans (old x y.property)

private abbrev Pt (A : Type) [lang.Structure A] := {x : A // InOrder x}

private noncomputable abbrev linear (o : OrderLaws A) : LinearOrder (Pt A) := by
  let r (x y : Pt A) := Below x.val y.val
  have sto : IsStrictTotalOrder (Pt A) r := {
    irrefl := fun x => o.irrefl x
    trans := fun x y z => o.trans x y z
    trichotomous := fun x y h k => Subtype.ext
      ((o.linear _ _ x.property y.property).resolve_right (fun e => e.elim h k)) }
  exact @linearOrderOfSTO (Pt A) r sto (Classical.decRel _)

/-- Match only finitely many order points at a time. The constants through h
are already present whenever the root is closed. -/
private theorem prescribe (l : Laws A) (r : Laws B) {P Q : Set A} (fin : Q.Finite)
    (sub : P ⊆ Q) {f : P → B} (m : (diagram h (Subtype.val : P → A)).Matches f) :
    ∃ v : {x : A // x ∈ Q ∧ InOrder x} → B, Function.Injective v ∧
      (∀ a, InOrder (v a)) ∧ (∀ a b, Below (v a) (v b) ↔ Below a.val b.val) ∧
      ∀ a : P, ∀ ha : InOrder a.val, f a = v ⟨a.val,sub a.property,ha⟩ := by
  classical
  let := linear l.order
  let : DecidableEq (Pt A) := (linear l.order).toDecidableEq
  let := linear r.order
  let : Nonempty (Pt B) := ⟨⟨_,r.order.value_mem 0⟩⟩
  let : DenselyOrdered (Pt B) := ⟨by
    intro x y lt
    obtain ⟨z,xz,zy⟩ := r.order.dense x y lt
    exact ⟨⟨z,(r.order.typed _ _ xz).2⟩,xz,zy⟩⟩
  let : NoMinOrder (Pt B) := ⟨by
    intro x
    obtain ⟨y,lt⟩ := r.order.noMin x x.property
    exact ⟨⟨y,(r.order.typed _ _ lt).1⟩,lt⟩⟩
  let : NoMaxOrder (Pt B) := ⟨by
    intro x
    obtain ⟨y,lt⟩ := r.order.noMax x x.property
    exact ⟨⟨y,(r.order.typed _ _ lt).2⟩,lt⟩⟩
  have eq : diagram h (Subtype.val : P → A) = diagram h f := eq_diagram rfl m
  have fo (a : P) : InOrder (f a) ↔ InOrder a.val := by
    rw [← inOrder_iff h f a, ← eq]
    exact inOrder_iff h Subtype.val a
  have fl (a b : P) : Below (f a) (f b) ↔ Below a.val b.val := by
    rw [← below_iff h f a b, ← eq]
    exact below_iff h Subtype.val a b
  have fs : {x : Pt A | x.val ∈ P}.Finite :=
    (fin.subset sub).preimage Subtype.val_injective.injOn
  have ft : {x : Pt A | x.val ∈ Q}.Finite := fin.preimage Subtype.val_injective.injOn
  let S := fs.toFinset
  let T := ft.toFinset
  let a : S → P := fun x => ⟨x.val.val, fs.mem_toFinset.mp x.property⟩
  let b : S → Pt B := fun x => ⟨f (a x), (fo _).mpr x.val.property⟩
  have mono : StrictMono b := fun x y lt => (fl (a x) (a y)).mpr lt
  obtain ⟨g,old⟩ := extendOrder S (OrderEmbedding.ofStrictMono b mono) T
  let e : {x : A // x ∈ Q ∧ InOrder x} → (T ∪ S : Finset (Pt A)) :=
    fun x => ⟨⟨x.val,x.property.2⟩,Finset.mem_union_left _ (ft.mem_toFinset.mpr x.property.1)⟩
  refine ⟨fun x => (g (e x)).val, ?_, fun x => (g (e x)).property,
    fun x y => g.lt_iff_lt, ?_⟩
  · intro x y eq
    have he := g.injective (Subtype.ext eq : g (e x) = g (e y))
    exact Subtype.ext (congrArg (fun z : (T ∪ S : Finset (Pt A)) => z.val.val) he)
  · intro x ho
    let z : S := ⟨⟨x.val,ho⟩,fs.mem_toFinset.mpr x.property⟩
    exact congrArg (Subtype.val : Pt B → B)
      (old z (Finset.mem_union_right _ z.property)).symm

/-- The two lists use the same indices. A move in the other direction
therefore just exchanges them. -/
structure Match (h : ℕ) (A B : Type) [lang.Structure A] [lang.Structure B] where
  ι : Type
  fin : Finite ι
  a : ι → A
  b : ι → B
  ia : Function.Injective a
  ib : Function.Injective b
  ca : ClosedThrough h (Set.range a)
  cb : ClosedThrough h (Set.range b)
  ka : ∀ i, Retained h (a i)
  kb : ∀ i, Retained h (b i)
  same : diagram h a = diagram h b
  marks : ∀ i < h, ∃ j, Marked i (a j) ∧ Marked i (b j)

namespace Match

variable (p : Match h A B)

/-- The graph of the finite partial bijection on the ambient carriers. -/
def Rel (x : A) (y : B) := ∃ j, p.a j = x ∧ p.b j = y

instance : Preorder (Match h A B) where
  le p q := ∀ ⦃x y⦄, p.Rel x y → q.Rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ hp hq _ _ h := hq (hp h)

def flip : Match h B A :=
  ⟨p.ι,p.fin,p.b,p.a,p.ib,p.ia,p.cb,p.ca,p.kb,p.ka,p.same.symm,fun i hi => by
    obtain ⟨j,a,b⟩ := p.marks i hi
    exact ⟨j,b,a⟩⟩

theorem pair {x y z t} (a : p.Rel x y) (b : p.Rel z t) : x = z ↔ y = t := by
  obtain ⟨i,rfl,rfl⟩ := a
  obtain ⟨j,rfl,rfl⟩ := b
  exact p.ia.eq_iff.trans p.ib.eq_iff.symm

/-- The matched representatives determine the same marked balls. -/
theorem marked (l : Laws A) (r : Laws B) (i : ℕ) (hi : i < h) (x : p.ι) :
    Marked i (p.b x) ↔ Marked i (p.a x) := by
  obtain ⟨z,ma,mb⟩ := p.marks i hi
  rw [marked_iff r.toLocalLaws p.ib p.cb hi mb x, marked_iff l.toLocalLaws p.ia p.ca hi ma x,
    p.same]

open FiniteClosure in
/-- Close after adjoining x, then prescribe the order on that finite closure. -/
theorem forth (l : Laws A) (r : Laws B) (pos : 0 < h) (x : A) (hx : Retained h x) :
    ∃ q : Match h A B, (∃ y, q.Rel x y) ∧ p ≤ q := by
  let := p.fin
  let P := Set.range p.a
  let Q := carrier h (insert x P)
  have keep : ∀ z ∈ insert x P, Retained h z := by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact hx
    · exact p.ka i
  have sq : P ⊆ Q := fun _ hp => subset_carrier _ _ (.inr hp)
  have xq : x ∈ Q := subset_carrier _ _ (.inl rfl)
  have fin : Q.Finite := carrier_finite l.toLocalLaws h ((Set.finite_range p.a).insert x)
  have cq : ClosedThrough h Q := carrier_closed l.toLocalLaws _ _
  have kq : ∀ z ∈ Q, Retained h z := carrier_retained l.toLocalLaws keep
  have mp : (diagram h p.a).Matches p.b := by rw [p.same]; exact diagram_matches _ _ p.ib
  obtain ⟨f,mf,ef⟩ := reindex_match p.ia mp (g := (Subtype.val : P → A))
    Subtype.val_injective (by rw [Subtype.range_val])
  obtain ⟨v,inj,mem,lt,agree⟩ := prescribe l r fin sq mf
  obtain ⟨g,mg,old,_⟩ := r.extend_many_local pos (l.finiteLaws_through h) fin sq p.ca cq kq
    mf inj mem lt agree
  have same : diagram h (Subtype.val : Q → A) = diagram h g := eq_diagram rfl mg
  let e : p.ι → Q := fun j => ⟨p.a j,sq (Set.mem_range_self _)⟩
  have eg (j) : g (e j) = p.b j :=
    (old ⟨_,Set.mem_range_self j⟩).trans (ef _ j rfl)
  have kg (j : Q) : Retained h (g j) := by
    rw [← retained_iff h g j, ← same]
    exact (retained_iff h Subtype.val j).mpr (kq _ j.property)
  let q : Match h A B :=
    ⟨Q,fin.to_subtype,Subtype.val,g,Subtype.val_injective,mg.1,
      by rw [Subtype.range_val]; exact cq,
      closed_range_of_match (l.finiteLaws_through h) r cq mg,
      fun j => kq _ j.property,kg,same,fun i hi => by
        obtain ⟨j,ma,mb⟩ := p.marks i hi
        exact ⟨e j,ma,by rw [eg]; exact mb⟩⟩
  refine ⟨q,⟨g ⟨x,xq⟩,⟨x,xq⟩,rfl,rfl⟩,?_⟩
  rintro _ _ ⟨j,rfl,rfl⟩
  exact ⟨e j,rfl,eg j⟩

theorem back (l : Laws A) (r : Laws B) (pos : 0 < h) (y : B) (hy : Retained h y) :
    ∃ q : Match h A B, (∃ x, q.Rel x y) ∧ p ≤ q := by
  obtain ⟨q,⟨x,j,b,a⟩,le⟩ := p.flip.forth r l pos y hy
  refine ⟨q.flip,⟨x,j,a,b⟩,?_⟩
  rintro _ _ ⟨i,rfl,rfl⟩
  obtain ⟨k,b,a⟩ := le (show p.flip.Rel (p.b i) (p.a i) from ⟨i,rfl,rfl⟩)
  exact ⟨k,a,b⟩

end Match

open UnsignedCode

private def Supported (A : Type) [lang.Structure A] (h : ℕ) {k : ℕ}
    (r : lang.Relations k) : Prop :=
  ∀ t : Fin k → A, RelMap r t → ∀ i, Retained h (t i)

private theorem unary (s : lang.Relations 1)
    (ty : ∀ x : A, RelMap s ![x] → Retained h x) : Supported A h s := by
  intro t ht i
  rw [show t = ![t 0] by funext j; fin_cases j; rfl] at ht
  rw [Subsingleton.elim i 0]
  exact ty _ ht

private theorem binary (s : lang.Relations 2)
    (ty : ∀ x y : A, RelMap s ![x,y] → Retained h x ∧ Retained h y) : Supported A h s := by
  intro t ht i
  rw [show t = ![t 0,t 1] by funext j; fin_cases j <;> rfl] at ht
  fin_cases i
  · exact (ty _ _ ht).1
  · exact (ty _ _ ht).2

variable (l : Laws A)

include l in
private theorem support_sim (i : ℕ) (hi : i < h) : Supported A h (similaritySymbol i) := by
  intro t ht j
  rw [show t = ![t 0,t 1,t 2] by funext k; fin_cases k <;> rfl] at ht
  have ty := l.nodes.similarity_typed i (t 0) (t 1) (t 2) ht
  fin_cases j
  · exact .inr (.inl ⟨i,hi,ty.1⟩)
  · exact .inr (.inl ⟨i,hi,ty.2.1⟩)
  · exact .inl ty.2.2.2

include l in
private theorem support_wt (i : ℕ) (hi : i < h) : Supported A h (weightSymbol i) := by
  intro t ht j
  rw [show t = ![t 0,t 1,t 2] by funext k; fin_cases k <;> rfl] at ht
  have ty := l.weights.typed i (t 0) (t 1) (t 2) ht
  fin_cases j
  · exact .inr (.inr ⟨i,hi,ty.1⟩)
  · exact .inr (.inr ⟨i,hi,ty.2.1⟩)
  · exact .inl ty.2.2.2

include l in
private theorem support_table (n : ℕ) [NeZero n] (hn : n ≤ h) :
    Supported A h (ForRule.tableSymbol .factorial n) := by
  intro t ht j
  have ty := l.typing.raw (n := n) t ht
  have := NeZero.ne n
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨⟨r,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact .inr (.inr ⟨n-1,by omega,ty.vertex r k⟩)
  | right j =>
    fin_cases j
    · obtain ⟨i,_,_,th⟩ := ty.grade
      exact .inl (l.order.threshold_mem i _ th)
    · obtain ⟨i,_,_,th⟩ := ty.entry
      exact .inl (l.order.threshold_mem i _ th)

include l in
private theorem support_transfer (n : ℕ) [NeZero n] (hn : n < h) :
    Supported A h (transferSymbol n) := by
  intro t ht j
  obtain ⟨z,a,y,_,rfl,nz,_,input,out⟩ := (l.maps n).raw_typed _ ht
  have rz : Retained h z := .inr (.inl ⟨n,hn,nz⟩)
  unfold transferPack
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact rz
    | right j =>
      rw [Fin.append_right]
      exact .inr (.inr ⟨n-1,by omega,input.2.1 j⟩)
  | right j =>
    rw [Fin.append_right]
    rcases out with rfl | o
    · exact rz
    · exact .inr (.inr ⟨n,hn,o.2.1 j⟩)

include l in
/-- No symbol through h sees an element outside the retained sorts. -/
theorem retained_of_rel {k : ℕ} (s : lang.Relations k) (hs : s.val.1 ≤ h)
    (t : Fin k → A) (rel : RelMap s t) : ∀ i, Retained h (t i) := by
  suffices Supported A h s from this t rel
  clear rel t
  have c (i) : Supported A h (thresholdSymbol i) :=
    unary _ fun x ht => .inl (l.order.threshold_mem i x ht)
  have nd (i) (hi : i < h) : Supported A h (SortTag.nodes i).symbol :=
    unary _ fun _ nx => .inr (.inl ⟨i,hi,nx⟩)
  have v (i) (hi : i < h) : Supported A h (SortTag.vertices i).symbol :=
    unary _ fun _ vx => .inr (.inr ⟨i,hi,vx⟩)
  have m (i) (hi : i < h) : Supported A h (markSymbol i) :=
    unary _ fun x mx => .inr (.inl ⟨i,hi,l.marks.typed i x mx⟩)
  rcases s with ⟨⟨i,r⟩,rfl⟩
  change i ≤ h at hs
  match i,r with
  | 0,.order => exact unary SortTag.order.symbol fun _ o => .inl o
  | 0,.lt =>
    refine binary ltSymbol fun x y xy => ?_
    exact ⟨.inl (l.order.typed x y xy).1,.inl (l.order.typed x y xy).2⟩
  | 0,.initial => exact c 0
  | 1,.constant => exact c 1
  | 1,.nodes => exact nd 0 hs
  | 1,.vertices => exact v 0 hs
  | 1,.marked => exact m 0 hs
  | 1,.similarity => exact support_sim l 0 hs
  | 1,.weight => exact support_wt l 0 hs
  | 1,.table => exact support_table l 1 hs
  | i+2,.inl .constant => exact c (i+2)
  | i+2,.inl .nodes => exact nd (i+1) hs
  | i+2,.inl .vertices => exact v (i+1) hs
  | i+2,.inl .marked => exact m (i+1) hs
  | i+2,.inl .similarity => exact support_sim l (i+1) hs
  | i+2,.inl .weight => exact support_wt l (i+1) hs
  | i+2,.inl .table => exact support_table l (i+2) hs
  | i+2,.inr .parent =>
    refine binary (parentSymbol i) fun x y p => ?_
    have ty := l.nodes.parent_typed i x y p
    exact ⟨.inr (.inl ⟨i+1,hs,ty.1⟩),.inr (.inl ⟨i,by omega,ty.2⟩)⟩
  | i+2,.inr .transport => exact support_transfer l (i+1) hs

private theorem unmarked_or_mark (s : Σ k, lang.Relations k) (hs : s.2.val.1 ≤ h) :
    s ∈ unmarkedSymbols h ∨ ∃ i < h, s = ⟨1,markSymbol i⟩ := by
  rw [mem_unmarkedSymbols]
  rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
  change i ≤ h at hs
  by_cases ok : Unmarked i r
  · exact .inl ⟨hs,ok⟩
  right
  match i with
  | 0 => exact (ok trivial).elim
  | 1 =>
    obtain rfl : r = Level.marked := not_not.mp ok
    exact ⟨0,hs,rfl⟩
  | i+2 =>
    obtain rfl : r = Sum.inl Level.marked := not_not.mp ok
    exact ⟨i+1,hs,rfl⟩

/-- A match preserves all atomic facts through h, including marks. -/
theorem Match.atom (p : Match h A B) (left : Laws A) (right : Laws B)
    (s : Σ k, lang.Relations k) (hs : s.2.val.1 ≤ h) (t : Fin s.1 → p.ι) :
    RelMap s.2 (p.b ∘ t) ↔ RelMap s.2 (p.a ∘ t) := by
  rcases unmarked_or_mark s hs with ok | ⟨i,hi,rfl⟩
  · have m : (diagram h p.a).Matches p.b := by rw [p.same]; exact diagram_matches _ _ p.ib
    exact m.2 ⟨s,ok⟩ t
  change RelMap (markSymbol i) (p.b ∘ t) ↔ RelMap (markSymbol i) (p.a ∘ t)
  rw [show p.b ∘ t = ![p.b (t 0)] by funext j; fin_cases j; rfl,
    show p.a ∘ t = ![p.a (t 0)] by funext j; fin_cases j; rfl]
  exact p.marked left right i hi _

private abbrev Live (h : ℕ) (A : Type) [lang.Structure A] := {x : A // Retained h x}
private abbrev Free (h : ℕ) (A : Type) [lang.Structure A] := {x : A // ¬ Retained h x}

private theorem node_index (ord : OrderLaws A) {i j : ℕ} {x : A}
    (a : Node i x) (b : Node j x) : i = j := by
  by_contra ne
  exact ord.disjoint (.nodes i) (.nodes j) (by simpa using ne) x a b

include l in
/-- Marked nodes at distinct higher levels give infinitely many elements
outside the retained sorts, even in models without unused elements. -/
theorem infinite_free (h : ℕ) : Infinite {x : A // ¬ Retained h x} := by
  choose a ma using l.marks.nonempty
  have node (i) := l.marks.typed i _ (ma i)
  have free (n : ℕ) : ¬ Retained h (a (h+n)) := by
    rintro (o|⟨i,hi,nd⟩|⟨i,_,v⟩)
    · exact l.order.disjoint (.nodes (h+n)) .order (by simp) _ (node _) o
    · have := node_index l.order (node _) nd
      omega
    · exact l.order.disjoint (.nodes (h+n)) (.vertices i) (by simp) _ (node _) v
  apply Infinite.of_injective (fun n : ℕ => (⟨_,free n⟩ : Free h A))
  intro n m eq
  have e : a (h+n) = a (h+m) := congrArg Subtype.val eq
  exact Nat.add_left_cancel (node_index l.order (node (h+n)) (e.symm ▸ node (h+m) : Node (h+m) _))

/-- A finite restriction of an injection between countably infinite sets
can be completed by matching the two infinite complements. -/
private theorem completeInjection {X Y : Type} [Countable X] [Countable Y] [Infinite X] [Infinite Y]
    (g : X → Y) (inj : Function.Injective g) (S : Set X) (fin : S.Finite) :
    ∃ e : X ≃ Y, ∀ x ∈ S, e x = g x := by
  classical
  let k : S → Y := fun x => g x.val
  let f := Equiv.ofInjective k (inj.comp Subtype.val_injective)
  let : Finite S := fin.to_subtype
  let : Infinite (Sᶜ : Set X) := Set.infinite_coe_iff.mpr fin.infinite_compl
  let : Infinite ((Set.range k)ᶜ : Set Y) :=
    Set.infinite_coe_iff.mpr (Set.finite_range k).infinite_compl
  obtain ⟨d⟩ : Nonempty ((Sᶜ : Set X) ≃ ((Set.range k)ᶜ : Set Y)) := nonempty_equiv_of_countable
  refine ⟨(Equiv.Set.sumCompl S).symm.trans ((Equiv.sumCongr f d).trans
    (Equiv.Set.sumCompl (Set.range k))), fun x hx => ?_⟩
  simp only [Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem hx]
  rfl

/-- Exhaust the two retained parts by a countable increasing chain of matches. -/
private theorem stages [Countable A] [Countable B] (left : Laws A) (right : Laws B)
    (pos : 0 < h) (p : Match h A B) :
    ∃ (c : ℕ → Match h A B) (e : Live h A ≃ Live h B), Monotone c ∧ p ≤ c 0 ∧
      ∀ a : Live h A, ∃ n, (c n).Rel a.val (e a).val := by
  let _ := Encodable.ofCountable (Live h A ⊕ Live h B)
  let D : Live h A ⊕ Live h B → Order.Cofinal (Match h A B)
    | .inl a => ⟨{q | ∃ b, q.Rel a.val b},fun q => q.forth left right pos a a.property⟩
    | .inr b => ⟨{q | ∃ a, q.Rel a b.val},fun q => q.back left right pos b b.property⟩
  let c := Order.sequenceOfCofinals p D
  have mono : Monotone c := Order.sequenceOfCofinals.monotone p D
  have total (a : Live h A) : ∃ b : Live h B, ∃ n, (c n).Rel a.val b.val := by
    obtain ⟨n,b,j,eq,rfl⟩ : ∃ n b, (c n).Rel a.val b :=
      ⟨_,Order.sequenceOfCofinals.encode_mem p D (.inl a)⟩
    exact ⟨⟨_,(c n).kb j⟩,n,j,eq,rfl⟩
  choose g hg using total
  have pair {n m x y z t} (a : (c n).Rel x y) (b : (c m).Rel z t) :
      x = z ↔ y = t :=
    (c (max n m)).pair (mono (le_max_left n m) a) (mono (le_max_right n m) b)
  have bij : Function.Bijective g := by
    constructor
    · intro x y eq
      obtain ⟨n,a⟩ := hg x
      obtain ⟨m,b⟩ := hg y
      exact Subtype.ext ((pair a b).mpr (congrArg Subtype.val eq))
    · intro y
      obtain ⟨n,x,j,rfl,eq⟩ : ∃ n x, (c n).Rel x y.val :=
        ⟨_,Order.sequenceOfCofinals.encode_mem p D (.inr y)⟩
      let a : Live h A := ⟨_,(c n).ka j⟩
      obtain ⟨m,b⟩ := hg a
      have old : (c n).Rel a.val y.val := ⟨j,rfl,eq⟩
      exact ⟨a,Subtype.ext ((pair b old).mp rfl)⟩
  exact ⟨c,Equiv.ofBijective g bij,mono,le_refl p,hg⟩

/-- Globalize a closed marked match. The bijection on the omitted
elements can be specified independently of the finite match. -/
theorem Match.extend [Countable A] [Countable B] (p : Match h A B)
    (left : Laws A) (right : Laws B) (pos : 0 < h)
    (d : {x : A // ¬ Retained h x} ≃ {y : B // ¬ Retained h y}) :
    ∃ e : A ≃ B, (∀ {k} (s : lang.Relations k), s.val.1 ≤ h →
      ∀ a : Fin k → A, RelMap s (e ∘ a) ↔ RelMap s a) ∧
      (∀ i, e (p.a i) = p.b i) ∧ ∀ x, ∀ hx : ¬ Retained h x, e x = (d ⟨x,hx⟩).val := by
  classical
  obtain ⟨c,g,mono,start,hg⟩ := stages left right pos p
  let e := (Equiv.sumCompl (Retained h : A → Prop)).symm.trans
    ((Equiv.sumCongr g d).trans (Equiv.sumCompl (Retained h : B → Prop)))
  have live (x : A) (hx : Retained h x) : e x = (g ⟨x,hx⟩).val := by
    simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hx]
    rfl
  have free (x : A) (hx : ¬ Retained h x) : e x = (d ⟨x,hx⟩).val := by
    simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hx]
    rfl
  have hit (x : A) (hx : Retained h x) : ∃ n, (c n).Rel x (e x) := by
    rw [live x hx]
    exact hg ⟨x,hx⟩
  refine ⟨e,?_,?_,free⟩
  · intro k s hs a
    by_cases ok : ∀ i, Retained h (a i)
    · choose n hn using fun i => hit (a i) (ok i)
      let m := Finset.univ.sup n
      have all (i) : (c m).Rel (a i) (e (a i)) :=
        mono (show n i ≤ m from Finset.le_sup (Finset.mem_univ i)) (hn i)
      unfold Rel at all
      choose t ha hb using all
      have eq₁ : (c m).a ∘ t = a := funext ha
      have eq₂ : (c m).b ∘ t = e ∘ a := funext hb
      have eq := (c m).atom left right ⟨k,s⟩ hs t
      rw [eq₁,eq₂] at eq
      exact eq
    · constructor
      · intro rt
        apply False.elim
        apply ok
        intro i
        by_contra no
        have keep : Retained h (e (a i)) := retained_of_rel right s hs _ rt i
        rw [free _ no] at keep
        exact (d ⟨_,no⟩).property keep
      · exact fun rt => (ok (retained_of_rel left s hs _ rt)).elim
  · intro i
    obtain ⟨n,hn⟩ := hit _ (p.ka i)
    have old : p.Rel (p.a i) (p.b i) := ⟨i,rfl,rfl⟩
    exact ((c n).pair hn ((start.trans (mono (Nat.zero_le n))) old)).mp rfl

private theorem sort_map (f : A ↪[lang] B) (s : lang.Relations 1) (x : A) :
    RelMap s ![f x] ↔ RelMap s ![x] := by
  rw [← show f ∘ ![x] = ![f x] by funext i; fin_cases i; rfl]
  exact f.map_rel s _

private theorem keep_map (f : A ↪[lang] B) (x : A) : Retained h (f x) ↔ Retained h x := by
  unfold Retained Vertex Node InOrder InSort
  simp only [sort_map]

/-- At any positive height the restriction of an embedding to an
arbitrary finite subset extends to an isomorphism of the reduct. -/
theorem extend_embedding [Countable A] [Countable B] (left : Laws A) (right : Laws B)
    (pos : 0 < h) (f : A ↪[lang] B) {S : Set A} (fin : S.Finite) :
    ∃ e : A ≃ B, (∀ {k} (s : lang.Relations k), s.val.1 ≤ h →
      ∀ a : Fin k → A, RelMap s (e ∘ a) ↔ RelMap s a) ∧ ∀ x ∈ S, e x = f x := by
  let T := {x ∈ S | Retained h x}
  have ft : T.Finite := fin.subset fun _ hx => hx.1
  obtain ⟨D,z,fd,sub,kd,cd,path,mem⟩ :=
    left.toLocalLaws.finite_marked_closure pos ft (fun _ hx => hx.2)
  let a : D → A := Subtype.val
  let b : D → B := f ∘ a
  have m : (diagram h a).Matches b :=
    ⟨f.injective.comp Subtype.val_injective,fun s t => f.map_rel s.val.2 (a ∘ t)⟩
  let p : Match h A B :=
    ⟨D,fd.to_subtype,a,b,Subtype.val_injective,m.1,by
      change ClosedThrough h (Set.range (Subtype.val : D → A))
      rwa [Subtype.range_val],
      closed_range_of_match (left.finiteLaws_through h) right cd m,
      fun x => kd _ x.property,fun x => (keep_map f _).mpr (kd _ x.property),
      eq_diagram rfl m,fun i hi => by
        have ma := path.marked i (by omega)
        exact ⟨⟨_,mem i hi⟩,ma,(sort_map f (markSymbol i) _).mpr ma⟩⟩
  let u : Free h A → Free h B := fun x => ⟨f x,mt (keep_map f _).mp x.property⟩
  have inj : Function.Injective u := by
    intro x y eq
    have ev := congrArg Subtype.val eq
    exact Subtype.ext (f.injective ev)
  let : Infinite (Free h A) := infinite_free left h
  let : Infinite (Free h B) := infinite_free right h
  have fs : {x : Free h A | x.val ∈ S}.Finite := fin.preimage Subtype.val_injective.injOn
  obtain ⟨d,hd⟩ := completeInjection u inj _ fs
  obtain ⟨e,he,old,out⟩ := p.extend left right pos d
  refine ⟨e,he,fun x hx => ?_⟩
  by_cases k : Retained h x
  · exact old (⟨x,sub ⟨hx,k⟩⟩ : D)
  · exact (out x k).trans (congrArg Subtype.val (hd ⟨x,k⟩ hx))

private def height (s : Finset (Σ k, lang.Relations k)) :=
  s.sup (fun a => a.2.val.1) + 1

private theorem bound {k : ℕ} (s : Finset (Σ k, lang.Relations k))
    (r : lang.Relations k) (mem : (⟨k,r⟩ : Σ k, lang.Relations k) ∈ s) :
    r.val.1 ≤ height s :=
  Nat.le_succ_of_le (Finset.le_sup (f := fun a => a.2.val.1) mem)

end FiniteIso

open FiniteIso

/-- Every finite tuple of an auxiliary embedding can be prescribed
in an isomorphism on any given finite family of relations. -/
theorem finiteRelationExtensions : TriangleGraph.FiniteRelationExtensions theory := by
  intro A B ca cb f s n x
  obtain ⟨e,he,old⟩ := extend_embedding ((model_iff A).mp A.is_model) ((model_iff B).mp B.is_model)
    (show 0 < height s from Nat.succ_pos _) f (Set.finite_range x)
  exact ⟨e,fun R mem => he R (bound s R mem),fun i => old _ (Set.mem_range_self i)⟩

namespace FiniteIso

variable {A B : Type} [lang.Structure A] [lang.Structure B] {h : ℕ}

open UnsignedCode

/-- The starting diagram has all retained constants and one marked path. -/
private structure Spine (h : ℕ) (A : Type) [lang.Structure A] where
  laws : Laws A
  z : ℕ → A
  path : MarkedThrough (h-1) z

namespace Spine

private abbrev Index (h : ℕ) := Fin (h+1) ⊕ Fin h

private noncomputable def val (w : Spine h A) : Index h → A :=
  Sum.elim (fun i => w.laws.order.value i.val) (fun i => w.z i.val)

private theorem nd (p : Spine h A) (i : Fin h) : Node i.val (p.z i.val) :=
  p.laws.marks.typed _ _ (p.path.marked _ (by omega))

private theorem inj (p : Spine h A) : Function.Injective p.val := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Fin.ext (p.laws.order.value_injective e))
  · change p.laws.order.value i.val = p.z j.val at e
    exact (p.laws.order.disjoint .order (.nodes j.val) (by simp) _ (p.laws.order.value_mem i.val)
      (e.symm ▸ p.nd j)).elim
  · change p.z i.val = p.laws.order.value j.val at e
    exact (p.laws.order.disjoint (.nodes i.val) .order (by simp) _ (p.nd i)
      (e.symm ▸ p.laws.order.value_mem j.val)).elim
  · change p.z i.val = p.z j.val at e
    exact congrArg Sum.inr (Fin.ext (node_index p.laws.order (p.nd i) (e.symm ▸ p.nd j)))

private theorem keep (p : Spine h A) (a : Index h) : Retained h (p.val a) := by
  cases a with
  | inl i => exact .inl (p.laws.order.value_mem i.val)
  | inr i => exact .inr (.inl ⟨_,i.isLt,p.nd i⟩)

private theorem fromOrder (p : Spine h A) {x : Index h} (o : InOrder (p.val x)) :
    ∃ i, x = Sum.inl i := by
  cases x with
  | inl i => exact ⟨_,rfl⟩
  | inr i => exact (p.laws.order.disjoint (.nodes i.val) .order (by simp) _ (p.nd i) o).elim

private theorem fromNode (p : Spine h A) {x : Index h} {n : ℕ} (nx : Node n (p.val x)) :
    ∃ i : Fin h, x = Sum.inr i ∧ i.val = n := by
  cases x with
  | inl i =>
    exact (p.laws.order.disjoint .order (.nodes n) (by simp) _
      (p.laws.order.value_mem i.val) nx).elim
  | inr i => exact ⟨i,rfl,node_index p.laws.order (p.nd i) nx⟩

private theorem noVertex (p : Spine h A) (x : Index h) {n : ℕ} : ¬ Vertex n (p.val x) := by
  cases x with
  | inl i =>
    exact p.laws.order.disjoint .order (.vertices n) (by simp) _ (p.laws.order.value_mem i.val)
  | inr i => exact p.laws.order.disjoint (.nodes i.val) (.vertices n) (by simp) _ (p.nd i)

private theorem noSim (p : Spine h A) {n : ℕ} (x y : Index h) {t : A} :
    ¬ Similarity n (p.val x) (p.val y) t := by
  intro s
  obtain ⟨a,b,ne,_⟩ := p.laws.nodes.similarity_typed _ _ _ _ s
  obtain ⟨i,rfl,rfl⟩ := p.fromNode a
  obtain ⟨j,rfl,eq⟩ := p.fromNode b
  exact ne (congrArg p.val (congrArg Sum.inr (Fin.ext eq.symm)))

private theorem closed (p : Spine h A) : ClosedThrough h (Set.range p.val) := by
  constructor
  · rintro i hi _ ⟨x,rfl⟩ y par
    have nx := (p.laws.nodes.parent_typed i _ _ par).1
    obtain ⟨j,rfl,eq⟩ := p.fromNode nx
    change Parent i (p.z j.val) y at par
    rw [eq] at par
    have hp := p.path.parent i (by omega)
    exact ⟨.inr ⟨i,by omega⟩,(p.laws.nodes.parent i _ (p.laws.nodes.parent_typed _ _ _ hp).1).unique
      hp par⟩
  · intro n nz hn z _ a ha y tr
    obtain ⟨_,_,_,input,_⟩ := (p.laws.maps n).typed _ _ _ tr
    let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)⟩
    obtain ⟨x,eq⟩ := ha (Set.mem_range_self j)
    exact (p.noVertex x (eq.symm ▸ input.2.1 j : Vertex (n-1) (p.val x))).elim
  · intro i hi x hx
    exact ⟨.inl ⟨i,by omega⟩,((p.laws.order.threshold_iff i x).mp hx).symm⟩
  · rintro i hi _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ t s
    exact (p.noSim x y s).elim
  · rintro i hi _ ⟨x,rfl⟩ y _ t w
    exact (p.noVertex x (p.laws.weights.typed i _ _ _ w).1).elim

private def Sends (p : Spine h A) (q : Spine h B) {k : ℕ} (s : lang.Relations k) : Prop :=
  ∀ t : Fin k → Index h, RelMap s (p.val ∘ t) → RelMap s (q.val ∘ t)

private theorem one (p : Spine h A) (q : Spine h B) (s : lang.Relations 1)
    (f : ∀ x, RelMap s ![p.val x] → RelMap s ![q.val x]) : p.Sends q s := by
  intro t
  rw [show p.val ∘ t = ![p.val (t 0)] by funext j; fin_cases j; rfl,
    show q.val ∘ t = ![q.val (t 0)] by funext j; fin_cases j; rfl]
  exact f _

private theorem two (p : Spine h A) (q : Spine h B) (s : lang.Relations 2)
    (f : ∀ x y, RelMap s ![p.val x,p.val y] → RelMap s ![q.val x,q.val y]) : p.Sends q s := by
  intro t
  rw [show p.val ∘ t = ![p.val (t 0),p.val (t 1)] by funext j; fin_cases j <;> rfl,
    show q.val ∘ t = ![q.val (t 0),q.val (t 1)] by funext j; fin_cases j <;> rfl]
  exact f _ _

private theorem sendsParent (p : Spine h A) (q : Spine h B) (i : ℕ) :
    p.Sends q (parentSymbol i) := by
  apply p.two
  intro x y par
  obtain ⟨a,b⟩ := p.laws.nodes.parent_typed i (p.val x) (p.val y) par
  obtain ⟨j,rfl,e⟩ := p.fromNode a
  obtain ⟨k,rfl,d⟩ := p.fromNode b
  change Parent i (q.z j.val) (q.z k.val)
  rw [e,d]
  exact q.path.parent i (by omega)

private theorem sendsSim (p : Spine h A) (q : Spine h B) (i : ℕ) :
    p.Sends q (similaritySymbol i) := by
  intro t ht
  rw [show p.val ∘ t = ![p.val (t 0),p.val (t 1),p.val (t 2)] by
    funext j; fin_cases j <;> rfl] at ht
  exact (p.noSim (n := i) (t 0) (t 1) (t := p.val (t 2)) ht).elim

private theorem sendsWt (p : Spine h A) (q : Spine h B) (i : ℕ) :
    p.Sends q (weightSymbol i) := by
  intro t ht
  rw [show p.val ∘ t = ![p.val (t 0),p.val (t 1),p.val (t 2)] by
    funext j; fin_cases j <;> rfl] at ht
  exact (p.noVertex (t 0)
    (p.laws.weights.typed i (p.val (t 0)) (p.val (t 1)) (p.val (t 2)) ht).1).elim

private theorem sendsTable (p : Spine h A) (q : Spine h B) (n : ℕ) [NeZero n] :
    p.Sends q (ForRule.tableSymbol .factorial n) := by
  intro t ht
  let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)⟩
  exact (p.noVertex (t (RowTyping.pos n 0 j)) ((p.laws.typing.raw (n := n) _ ht).vertex 0 j)).elim

private theorem sendsTransfer (p : Spine h A) (q : Spine h B) (n : ℕ) [NeZero n] :
    p.Sends q (transferSymbol n) := by
  intro t ht
  obtain ⟨z,a,y,_,eq,_,_,input,_⟩ := (p.laws.maps n).raw_typed _ ht
  let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)⟩
  let k := Fin.castAdd (width (n+1)) (Fin.natAdd 1 j)
  have e : a j = p.val (t k) := by
    simpa only [k,transferPack,Fin.append_left,Fin.append_right,Function.comp_apply] using
      congrFun eq k
  exact (p.noVertex (t k) (e ▸ input.2.1 j : Vertex (n-1) (p.val (t k)))).elim

private theorem sends (p : Spine h A) (q : Spine h B) (s : Σ k, lang.Relations k)
    (hs : s ∈ unmarkedSymbols h) :
    p.Sends q s.2 := by
  have th (i) : p.Sends q (thresholdSymbol i) := by
    apply p.one
    intro x hx
    obtain ⟨j,rfl⟩ := p.fromOrder (p.laws.order.threshold_mem i _ hx)
    have eq : j.val = i := p.laws.order.value_injective ((p.laws.order.threshold_iff i _).mp hx)
    exact (q.laws.order.threshold_iff i _).mpr (congrArg q.laws.order.value eq)
  have nds (i) : p.Sends q (SortTag.nodes i).symbol := by
    apply p.one
    intro x hx
    obtain ⟨j,rfl,rfl⟩ := p.fromNode (n := i) hx
    exact q.nd j
  have vert (i) : p.Sends q (SortTag.vertices i).symbol :=
    p.one q _ fun x hx => (p.noVertex x (n := i) hx).elim
  rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
  have um : Unmarked i r := ((mem_unmarkedSymbols h _).mp hs).2
  match i,r with
  | 0,.order =>
    apply p.one q SortTag.order.symbol
    intro x ho
    obtain ⟨j,rfl⟩ := p.fromOrder ho
    exact q.laws.order.value_mem j.val
  | 0,.lt =>
    apply p.two q ltSymbol
    intro x y xy
    obtain ⟨a,b⟩ := p.laws.order.typed (p.val x) (p.val y) xy
    obtain ⟨i,rfl⟩ := p.fromOrder a
    obtain ⟨j,rfl⟩ := p.fromOrder b
    exact q.laws.order.value_lt ((p.laws.order.value_lt_iff i.val j.val).mp xy)
  | 0,.initial => exact th 0
  | 1,.constant => exact th 1
  | 1,.nodes => exact nds 0
  | 1,.vertices => exact vert 0
  | 1,.marked => exact (um rfl).elim
  | 1,.similarity => exact p.sendsSim q 0
  | 1,.weight => exact p.sendsWt q 0
  | 1,.table => exact p.sendsTable q 1
  | i+2,.inl .constant => exact th (i+2)
  | i+2,.inl .nodes => exact nds (i+1)
  | i+2,.inl .vertices => exact vert (i+1)
  | _+2,.inl .marked => exact (um rfl).elim
  | i+2,.inl .similarity => exact p.sendsSim q (i+1)
  | i+2,.inl .weight => exact p.sendsWt q (i+1)
  | i+2,.inl .table => exact p.sendsTable q (i+2)
  | i+2,.inr .parent => exact p.sendsParent q i
  | i+2,.inr .transport => exact p.sendsTransfer q (i+1)

private noncomputable def start (p : Spine h A) (q : Spine h B) : Match h A B where
  ι := Index h
  fin := inferInstance
  a := p.val
  b := q.val
  ia := p.inj
  ib := q.inj
  ca := p.closed
  cb := q.closed
  ka := p.keep
  kb := q.keep
  same := eq_diagram rfl (show (diagram h p.val).Matches q.val from
    ⟨q.inj,fun s t => ⟨q.sends p s.val s.property t,p.sends q s.val s.property t⟩⟩)
  marks i hi := ⟨.inr ⟨i,hi⟩,p.path.marked _ (by omega),q.path.marked _ (by omega)⟩

end Spine

/-- Countable models have isomorphic reducts through every positive
height, including all the mark predicates at those levels. -/
theorem isomorphic [Countable A] [Countable B] (left : Laws A) (right : Laws B)
    (pos : 0 < h) :
    ∃ e : A ≃ B, ∀ {k} (s : lang.Relations k), s.val.1 ≤ h →
      ∀ a : Fin k → A, RelMap s (e ∘ a) ↔ RelMap s a := by
  obtain ⟨a,pa⟩ := exists_markedThrough left.nodes left.marks (h-1)
  obtain ⟨b,pb⟩ := exists_markedThrough right.nodes right.marks (h-1)
  let p := Spine.start (h := h) ⟨left,a,pa⟩ ⟨right,b,pb⟩
  let : Infinite (Free h A) := infinite_free left h
  let : Infinite (Free h B) := infinite_free right h
  obtain ⟨d⟩ : Nonempty (Free h A ≃ Free h B) := nonempty_equiv_of_countable
  obtain ⟨e,he,_⟩ := p.extend left right pos d
  exact ⟨e,he⟩

end FiniteIso

/-- Any two countable models of the auxiliary theory agree up to
isomorphism on every finite family of relation symbols. -/
theorem finiteRelationIsomorphisms : TriangleGraph.FiniteRelationIsomorphisms theory := by
  intro A B ca cb s
  obtain ⟨e,he⟩ := isomorphic ((model_iff A).mp A.is_model) ((model_iff B).mp B.is_model)
    (show 0 < height s from Nat.succ_pos _)
  exact ⟨e,fun R mem => he R (bound s R mem)⟩

end VCSimpler.FO.Auxiliary
