module

public import VCSimpler.FO.AuxiliaryOnePoint
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Powerset

/-! # S5 for arbitrary closed inclusions

Add the prescribed order values, then vertices in descending level order,
then nodes in ascending level order. `Laws.extend_many_same_order_along`
handles a root enumerated by an injection when no order values are new.
`Laws.extend_many_along` permits new order values as well. For models,
`Laws.extend_many_in_models` returns a closed image and
`Laws.extend_many_closure` first closes a finite set of requested points.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction

variable {A M : Type} [lang.Structure A] [lang.Structure M] {h : ℕ}
  {P Q : Set A} {f : P → M} {u : {x : A // InOrder x} → M}

namespace ManyPoints

/-- Rank vertices from the top down, and nodes from the bottom up.
Order points are already present when we start using these ranks. -/
private inductive Rank (h : ℕ) (x : A) : ℕ → Prop
  | vertex (i : ℕ) (hi : i < h) (v : Vertex i x) : Rank h x (h-i)
  | node (i : ℕ) (hi : i < h) (v : Node i x) : Rank h x (h+i+1)

variable {z : A} {r : ℕ} (src : FiniteLaws h A MapBlockLaws)

private theorem Rank.notOrder (hz : Rank h z r) (o : FiniteOrderLaws h A) : ¬ InOrder z := by
  cases hz with
  | vertex i _ v => exact o.disjoint (.vertices i) .order (by simp) z v
  | node i _ v => exact o.disjoint (.nodes i) .order (by simp) z v

private theorem Rank.of_node (hz : Rank h z r) (o : FiniteOrderLaws h A)
    {i : ℕ} (n : Node i z) : r = h+i+1 := by
  cases hz with
  | vertex j _ v => exact (o.disjoint (.nodes i) (.vertices j) (by simp) z n v).elim
  | node j _ v =>
    have e : i = j := by
      by_contra ne
      exact o.disjoint (.nodes i) (.nodes j) (by simpa using ne) z n v
    rw [e]

private theorem Rank.of_vertex (hz : Rank h z r) (o : FiniteOrderLaws h A)
    {i : ℕ} (n : Vertex i z) : r = h-i := by
  cases hz with
  | node j _ v => exact (o.disjoint (.vertices i) (.nodes j) (by simp) z n v).elim
  | vertex j _ v =>
    have e : i = j := by
      by_contra ne
      exact o.disjoint (.vertices i) (.vertices j) (by simpa using ne) z n v
    rw [e]

include src in
private theorem insert_closed (sub : P ⊆ Q) (root : ClosedThrough h P)
    (closed : ClosedThrough h Q) (orders : ∀ a ∈ Q, InOrder a → a ∈ P)
    (mem : z ∈ Q) (hz : Rank h z r)
    (earlier : ∀ a ∈ Q, ∀ j, Rank h a j → j < r → a ∈ P) :
    ClosedThrough h (insert z P) := by
  have inc := Set.insert_subset mem sub
  constructor
  · intro i hi a ha p par
    rcases Set.mem_insert_iff.mp ha with rfl | old
    · have ty := src.nodes.parent_typed _ _ _ par
      have eq := hz.of_node src.order ty.1
      exact .inr (earlier p (closed.parent _ hi _ mem _ par) _ (.node i (by omega) ty.2)
        (by omega))
    · exact .inr (root.parent _ hi _ old _ par)
  · intro n nz hn b hb a ha y tr
    have rangeQ := closed.transfer n hn b (inc hb) a (ha.trans inc) y tr
    obtain ⟨t,nb,_,input,out⟩ := (src.maps n hn).typed _ _ _ tr
    rcases out with undef | output
    · rintro _ ⟨j,rfl⟩
      rw [undef]
      exact hb
    have higher : h-n < r ∨ (b ∈ P ∧ Set.range a ⊆ P) := by
      by_cases lt : h-n < r
      · exact .inl lt
      right
      constructor
      · refine (Set.mem_insert_iff.mp hb).resolve_left ?_
        intro e
        have eq := hz.of_node src.order (e ▸ nb)
        omega
      · rintro _ ⟨i,rfl⟩
        refine (Set.mem_insert_iff.mp (ha (Set.mem_range_self i))).resolve_left ?_
        intro e
        have eq := hz.of_vertex src.order (e ▸ input.2.1 i)
        have := NeZero.ne n
        omega
    rcases higher with lt | ⟨old,oldA⟩
    · rintro _ ⟨j,rfl⟩
      have v : Vertex n (y j) := output.2.1 j
      exact .inr (earlier _ (rangeQ (Set.mem_range_self j)) _ (.vertex n hn v) lt)
    · exact (root.transfer n hn b old a oldA y tr).trans (Set.subset_insert _ _)
  · exact fun i hi x t => .inr (root.threshold i hi x t)
  · intro i hi x hx y hy t s
    exact .inr (orders _ (closed.similarity i hi _ (inc hx) _ (inc hy) _ s)
      (src.nodes.similarity_typed _ _ _ _ s).2.2.2)
  · intro i hi x hx y hy t w
    exact .inr (orders _ (closed.weight i hi _ (inc hx) _ (inc hy) _ w)
      (src.weights.typed _ _ _ _ w).2.2.2)

include src in
/-- The least rank still missing can be inserted without breaking closure. -/
theorem next_closed (sub : P ⊆ Q) (root : ClosedThrough h P) (closed : ClosedThrough h Q)
    (keep : ∀ a ∈ Q, Retained h a) (orders : ∀ a ∈ Q, InOrder a → a ∈ P) (ne : P ≠ Q) :
    ∃ z ∈ Q, z ∉ P ∧ ¬ InOrder z ∧ ClosedThrough h (insert z P) := by
  classical
  have ex : ∃ j, ∃ a ∈ Q, a ∉ P ∧ Rank h a j := by
    obtain ⟨x,hx,miss⟩ := Set.not_subset.mp (show ¬ Q ⊆ P from fun s => ne (sub.antisymm s))
    rcases keep x hx with o | ⟨i,hi,v⟩ | ⟨i,hi,v⟩
    · exact (miss (orders x hx o)).elim
    · exact ⟨_,x,hx,miss,.node i hi v⟩
    · exact ⟨_,x,hx,miss,.vertex i hi v⟩
  obtain ⟨x,hx,miss,rank⟩ := Nat.find_spec ex
  refine ⟨x,hx,miss,rank.notOrder src.order,insert_closed src sub root closed orders hx rank ?_⟩
  intro y hy j hj lt
  by_contra missing
  exact Nat.find_min ex lt ⟨y,hy,missing,hj⟩

end ManyPoints

/-- Extend over any finite closed inclusion once all order values are in
the root. Maximality iterates the insertion lemma without changing old values. -/
theorem Laws.extend_many_same_order_on (dst : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (fin : Q.Finite) (sub : P ⊆ Q)
    (root : ClosedThrough h P) (closed : ClosedThrough h Q) (keep : ∀ a ∈ Q, Retained h a)
    (orders : ∀ a ∈ Q, InOrder a → a ∈ P)
    (m : (diagram h (Subtype.val : P → A)).Matches f) :
    ∃ g : Q → M, (diagram h (Subtype.val : Q → A)).Matches g ∧
      ∀ a : P, g ⟨a.val, sub a.property⟩ = f a := by
  let candidates : Set (Set A) := {S | S ⊆ Q ∧ ClosedThrough h S ∧
    ∃ (inc : P ⊆ S) (v : S → M), (diagram h (Subtype.val : S → A)).Matches v ∧
      ∀ a : P, v ⟨a.val, inc a.property⟩ = f a}
  have finite : candidates.Finite := fin.powerset.subset fun _ hs => hs.1
  have start : P ∈ candidates := ⟨sub,root,Set.Subset.rfl,f,m,fun _ => rfl⟩
  obtain ⟨S,hs,maximal⟩ := finite.exists_maximal ⟨P,start⟩
  obtain ⟨sq,cs,ps,v,mv,ag⟩ := hs
  by_cases e : S = Q
  · subst S
    exact ⟨v,mv,ag⟩
  obtain ⟨z,hz,fresh,no,ci⟩ := ManyPoints.next_closed src sq cs closed keep
    (fun a ha o => ps (orders a ha o)) e
  have iq := Set.insert_subset hz sq
  obtain ⟨g,mg,old⟩ := dst.extend_insert pos src (fin.subset sq) cs ci
    (fun a ha => keep a (iq ha)) fresh no mv
  have larger : insert z S ∈ candidates := by
    refine ⟨iq,ci,ps.trans (Set.subset_insert z S),g,mg,fun a => ?_⟩
    exact (old ⟨a.val,ps a.property⟩).trans (ag a)
  exact (fresh (maximal larger (Set.subset_insert z S) (Set.mem_insert z S))).elim

/-- A finite piece of a larger structure with a separately indexed
root. In particular the ambient set of possible new vertices may be
infinite even when only finitely many of them are requested. -/
theorem Laws.extend_many_same_order_from {R : Type} (dst : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (fin : Q.Finite)
    {e : R → A} (inj : Function.Injective e) (sub : Set.range e ⊆ Q)
    (root : ClosedThrough h (Set.range e)) (closed : ClosedThrough h Q)
    (keep : ∀ a ∈ Q, Retained h a) (orders : ∀ a ∈ Q, InOrder a → a ∈ Set.range e)
    {v : R → M} (m : (diagram h e).Matches v) :
    ∃ g : Q → M, (diagram h (Subtype.val : Q → A)).Matches g ∧
      ∀ a, g ⟨e a,sub (Set.mem_range_self a)⟩ = v a := by
  obtain ⟨f,mf,eq⟩ := reindex_match inj m (g := (Subtype.val : Set.range e → A))
    Subtype.val_injective (by rw [Subtype.range_val])
  obtain ⟨g,mg,ag⟩ := dst.extend_many_same_order_on pos src fin sub root closed keep orders mf
  exact ⟨g,mg,fun a => (ag ⟨e a, Set.mem_range_self a⟩).trans (eq _ a rfl)⟩

private theorem closed_univ (h : ℕ) : ClosedThrough h (Set.univ : Set A) := by
  constructor <;> intros <;> first | exact Set.subset_univ _ | exact Set.mem_univ _

private def intoUniv (A : Type) : A ↪ (Set.univ : Set A) :=
  ⟨fun a => ⟨a, Set.mem_univ _⟩, fun _ _ e => congrArg Subtype.val e⟩

/-- Realize a finite structure over a closed root containing the entire order. -/
theorem Laws.extend_many_same_order [Finite A] (dst : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (keep : ∀ a : A, Retained h a)
    (root : ClosedThrough h P) (orders : ∀ a, InOrder a → a ∈ P)
    (m : (diagram h (Subtype.val : P → A)).Matches f) :
    ∃ g : A → M, (diagram h (id : A → A)).Matches g ∧ ∀ a : P, g a.val = f a := by
  obtain ⟨g,mg,ag⟩ := dst.extend_many_same_order_on pos src Set.finite_univ
    (Set.subset_univ P) root (closed_univ h) (fun a _ => keep a) (fun a _ => orders a) m
  exact ⟨g ∘ intoUniv A, mg.restrict (intoUniv A), ag⟩

/-- For example, an extension on a sum type can use Sum.inl as its root
map. Only the root and full diagram need closure checks. -/
theorem Laws.extend_many_same_order_along [Finite A] {R : Type} (dst : Laws M)
    (pos : 0 < h) (src : FiniteLaws h A MapBlockLaws) (keep : ∀ a : A, Retained h a)
    {e : R → A} (inj : Function.Injective e) (root : ClosedThrough h (Set.range e))
    (orders : ∀ a, InOrder a → a ∈ Set.range e)
    {v : R → M} (m : (diagram h e).Matches v) :
    ∃ g : A → M, (diagram h (id : A → A)).Matches g ∧ ∀ a, g (e a) = v a := by
  obtain ⟨f,mf,eq⟩ := reindex_match inj m (g := (Subtype.val : Set.range e → A))
    Subtype.val_injective (by rw [Subtype.range_val])
  obtain ⟨g,mg,ag⟩ := dst.extend_many_same_order pos src keep root orders mf
  exact ⟨g,mg,fun a => (ag ⟨e a, Set.mem_range_self a⟩).trans (eq _ a rfl)⟩


namespace ManyPoints

open UnsignedCode

variable {x : A} {i : ℕ} (src : FiniteLaws h A MapBlockLaws) (root : ClosedThrough h P)

include src in
private theorem node_mem (hx : x ∈ P ∨ InOrder x) (v : Node i x) : x ∈ P :=
  hx.resolve_right (src.order.disjoint (.nodes i) .order (by simp) x v)

include src in
private theorem vertex_mem (hx : x ∈ P ∨ InOrder x) (v : Vertex i x) : x ∈ P :=
  hx.resolve_right (src.order.disjoint (.vertices i) .order (by simp) x v)

/-- Adding only order elements cannot create a new tuple of this relation. -/
private def Confined (P : Set A) {k : ℕ} (r : lang.Relations k) : Prop :=
  ∀ t : Fin k → A, RelMap r t → (∀ j, t j ∈ P ∨ InOrder (t j)) → ∀ j, t j ∈ P

include root in
private theorem constant (i : ℕ) (hi : i ≤ h) : Confined P (thresholdSymbol i) := by
  intro t ht _ j
  rw [show t = ![t 0] by funext k; fin_cases k; rfl] at ht
  rw [Subsingleton.elim j 0]
  exact root.threshold i hi _ ht

include src in
private theorem sort (s : SortTag) (ne : s ≠ .order) : Confined P s.symbol := by
  intro t ht mem j
  rw [show t = ![t 0] by funext k; fin_cases k; rfl] at ht
  rw [Subsingleton.elim j 0]
  exact (mem 0).resolve_right (src.order.disjoint s .order ne (t 0) ht)

include src in
private theorem parent (i : ℕ) : Confined P (parentSymbol i) := by
  intro t ht mem j
  rw [show t = ![t 0,t 1] by funext k; fin_cases k <;> rfl] at ht
  have ty := src.nodes.parent_typed i (t 0) (t 1) ht
  fin_cases j
  · exact node_mem src (mem 0) ty.1
  · exact node_mem src (mem 1) ty.2

include src root

private theorem similarity (i : ℕ) (hi : i < h) : Confined P (similaritySymbol i) := by
  intro t ht mem j
  rw [show t = ![t 0,t 1,t 2] by funext k; fin_cases k <;> rfl] at ht
  have ty := src.nodes.similarity_typed i (t 0) (t 1) (t 2) ht
  have a := node_mem src (mem 0) ty.1
  have b := node_mem src (mem 1) ty.2.1
  fin_cases j
  · exact a
  · exact b
  · exact root.similarity i hi _ a _ b (t 2) ht

private theorem weight (i : ℕ) (hi : i < h) : Confined P (weightSymbol i) := by
  intro t ht mem j
  rw [show t = ![t 0,t 1,t 2] by funext k; fin_cases k <;> rfl] at ht
  have ty := src.weights.typed i (t 0) (t 1) (t 2) ht
  have a := vertex_mem src (mem 0) ty.1
  have b := vertex_mem src (mem 1) ty.2.1
  fin_cases j
  · exact a
  · exact b
  · exact root.weight i hi _ a _ b (t 2) ht

private theorem table (n : ℕ) [NeZero n] (hn : n ≤ h) :
    Confined P (ForRule.tableSymbol .factorial n) := by
  intro t ht mem j
  have ty := src.typing.raw (n := n) t ht
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨⟨r,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact vertex_mem src (mem _) (ty.vertex r k)
  | right j =>
    fin_cases j
    · obtain ⟨i,_,le,th⟩ := ty.grade
      exact root.threshold i (le.trans hn) _ th
    · obtain ⟨i,_,le,th⟩ := ty.entry
      exact root.threshold i (le.trans hn) _ th

private theorem transport (n : ℕ) [NeZero n] (hn : n < h) :
    Confined P (transferSymbol n) := by
  intro t ht mem j
  obtain ⟨z,a,y,rfl⟩ := exists_transferPack n t
  obtain ⟨_,nz,_,input,_⟩ := (src.maps n hn).typed z a y ht
  have mz : z ∈ P := node_mem src (by
    simpa only [transferPack, Fin.append_left] using
      mem (Fin.castAdd (width (n+1)) (Fin.castAdd (width n) (0 : Fin 1)))) nz
  have ma : Set.range a ⊆ P := by
    rintro _ ⟨k,rfl⟩
    apply vertex_mem src _ (input.2.1 k)
    simpa only [transferPack, Fin.append_left, Fin.append_right] using
      mem (Fin.castAdd (width (n+1)) (Fin.natAdd 1 k))
  have my := root.transfer n hn z mz a ma y ht
  unfold transferPack
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact mz
    | right j => rw [Fin.append_right]; exact ma (Set.mem_range_self j)
  | right j => rw [Fin.append_right]; exact my (Set.mem_range_self j)

private theorem confined (s : Σ k, lang.Relations k) (hs : s ∈ unmarkedSymbols h)
    (no : s ≠ ⟨1,SortTag.order.symbol⟩) (nl : s ≠ ⟨2,ltSymbol⟩) : Confined P s.2 := by
  rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
  obtain ⟨b,um⟩ : i ≤ h ∧ Unmarked i r := (mem_unmarkedSymbols h _).mp hs
  match i,r with
  | 0,.order => exact (no rfl).elim
  | 0,.lt => exact (nl rfl).elim
  | 0,.initial => exact constant root 0 b
  | 1,.constant => exact constant root 1 b
  | 1,.nodes => exact sort src (.nodes 0) (by simp)
  | 1,.vertices => exact sort src (.vertices 0) (by simp)
  | 1,.marked => exact (um rfl).elim
  | 1,.similarity => exact similarity src root 0 b
  | 1,.weight => exact weight src root 0 b
  | 1,.table => exact table src root 1 b
  | i+2,.inl .constant => exact constant root (i+2) b
  | i+2,.inl .nodes => exact sort src (.nodes (i+1)) (by simp)
  | i+2,.inl .vertices => exact sort src (.vertices (i+1)) (by simp)
  | _+2,.inl .marked => exact (um rfl).elim
  | i+2,.inl .similarity => exact similarity src root (i+1) b
  | i+2,.inl .weight => exact weight src root (i+1) b
  | i+2,.inl .table => exact table src root (i+2) b
  | i+2,.inr .parent => exact parent src i
  | i+2,.inr .transport => exact transport src root (i+1) b

end ManyPoints

/-- To adjoin order points to a closed root, checking the order and
injectivity suffices. In particular a new point cannot realize a previously
false atom involving a weight, similarity, table entry, or map. -/
theorem Restriction.match_add_orders (src : FiniteLaws h A MapBlockLaws) (dst : Laws M)
    (sub : P ⊆ Q) (root : ClosedThrough h P) (extra : ∀ x ∈ Q, x ∈ P ∨ InOrder x)
    (m : (diagram h (Subtype.val : P → A)).Matches f) {g : Q → M}
    (old : ∀ a : P, g ⟨a.val, sub a.property⟩ = f a)
    (inj : Function.Injective g) (ord : ∀ a : Q, InOrder (g a) ↔ InOrder a.val)
    (lt : ∀ a b : Q, Below (g a) (g b) ↔ Below a.val b.val) :
    (diagram h (Subtype.val : Q → A)).Matches g := by
  have target := closed_range_of_match src dst root m
  refine ⟨inj, ?_⟩
  rintro ⟨s,hs⟩ a
  change RelMap s.2 (g ∘ a) ↔ RelMap s.2 (Subtype.val ∘ a)
  by_cases no : s = ⟨1,SortTag.order.symbol⟩
  · subst s
    change RelMap SortTag.order.symbol (g ∘ a) ↔ RelMap SortTag.order.symbol (Subtype.val ∘ a)
    rw [show g ∘ a = ![g (a 0)] by funext j; fin_cases j; rfl,
      show Subtype.val ∘ a = ![(a 0).val] by funext j; fin_cases j; rfl]
    exact ord _
  by_cases nl : s = ⟨2,ltSymbol⟩
  · subst s
    change RelMap ltSymbol (g ∘ a) ↔ RelMap ltSymbol (Subtype.val ∘ a)
    rw [show g ∘ a = ![g (a 0),g (a 1)] by funext j; fin_cases j <;> rfl,
      show Subtype.val ∘ a = ![(a 0).val,(a 1).val] by funext j; fin_cases j <;> rfl]
    exact lt _ _
  by_cases all : ∀ i, (a i).val ∈ P
  · let t : Fin s.1 → P := fun i => ⟨(a i).val,all i⟩
    rw [show g ∘ a = f ∘ t from funext fun i => old (t i)]
    exact m.2 ⟨s,hs⟩ t
  constructor
  · intro rel
    have mem (i) : g (a i) ∈ Set.range f ∨ InOrder (g (a i)) := by
      rcases extra _ (a i).property with p | o
      · exact .inl ⟨⟨_,p⟩,(old ⟨_,p⟩).symm⟩
      · exact .inr ((ord _).mpr o)
    apply False.elim
    apply all
    intro i
    obtain ⟨p,eq⟩ := ManyPoints.confined (dst.finiteLaws_through h) target s hs no nl
      (g ∘ a) rel mem i
    have e : (⟨p.val, sub p.property⟩ : Q) = a i := inj ((old p).trans eq)
    rw [← e]
    exact p.property
  · intro rel
    exact (all (ManyPoints.confined src root s hs no nl (Subtype.val ∘ a) rel
      (fun i => extra _ (a i).property))).elim

namespace ManyPoints

/-- The first stage of the construction is already closed before any
vertices are added. -/
theorem closed_orders (src : FiniteLaws h A MapBlockLaws)
    (root : ClosedThrough h P) (closed : ClosedThrough h Q) :
    ClosedThrough h {x | x ∈ Q ∧ (x ∈ P ∨ InOrder x)} := by
  constructor
  · intro i hi a ha p par
    have old := node_mem src ha.2 (src.nodes.parent_typed _ _ _ par).1
    exact ⟨closed.parent _ hi _ ha.1 _ par, .inl (root.parent _ hi _ old _ par)⟩
  · intro n nz hn z hz a ha y tr
    obtain ⟨_,nd,_,input,_⟩ := (src.maps n hn).typed z a y tr
    have pa : Set.range a ⊆ P := by
      rintro _ ⟨i,rfl⟩
      exact vertex_mem src (ha (Set.mem_range_self i)).2 (input.2.1 i)
    have qa : Set.range a ⊆ Q := fun _ hm => (ha hm).1
    exact fun _ hm => ⟨closed.transfer n hn z hz.1 a qa y tr hm,
      .inl (root.transfer n hn z (node_mem src hz.2 nd) a pa y tr hm)⟩
  · exact fun i hi x t => ⟨closed.threshold i hi x t,.inl (root.threshold i hi x t)⟩
  · intro i hi x hx y hy t s
    exact ⟨closed.similarity i hi _ hx.1 _ hy.1 _ s,
      .inr (src.nodes.similarity_typed _ _ _ _ s).2.2.2⟩
  · intro i hi x hx y hy t w
    exact ⟨closed.weight i hi _ hx.1 _ hy.1 _ w,
      .inr (src.weights.typed _ _ _ _ w).2.2.2⟩

end ManyPoints

/-- Arbitrary closed finite extensions in a possibly infinite ambient
structure. Only the order values in Q need to be prescribed. Preservation
of the named thresholds follows from agreement on the closed root. -/
theorem Laws.extend_many_local (dst : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (fin : Q.Finite) (sub : P ⊆ Q)
    (root : ClosedThrough h P) (closed : ClosedThrough h Q) (keep : ∀ a ∈ Q, Retained h a)
    (m : (diagram h (Subtype.val : P → A)).Matches f)
    {v : {x : A // x ∈ Q ∧ InOrder x} → M} (inj : Function.Injective v)
    (mem : ∀ a, InOrder (v a)) (lt : ∀ a b, Below (v a) (v b) ↔ Below a.val b.val)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = v ⟨a.val,sub a.property,ha⟩) :
    ∃ g : Q → M, (diagram h (Subtype.val : Q → A)).Matches g ∧
      (∀ a : P, g ⟨a.val, sub a.property⟩ = f a) ∧
      ∀ a : Q, ∀ ha : InOrder a.val, g a = v ⟨a.val,a.property,ha⟩ := by
  classical
  let S := {x : A | x ∈ Q ∧ (x ∈ P ∨ InOrder x)}
  have ps : P ⊆ S := fun _ hp => ⟨sub hp,.inl hp⟩
  have sq : S ⊆ Q := fun _ hs => hs.1
  let w : S → M := fun a => if ho : InOrder a.val then v ⟨a.val,a.property.1,ho⟩
    else f ⟨a.val,a.property.2.resolve_right ho⟩
  have wo (a : S) (ha : InOrder a.val) : w a = v ⟨a.val,a.property.1,ha⟩ := dite_eq_left ha
  have old (a : P) : w ⟨a.val,ps a.property⟩ = f a := by
    by_cases ha : InOrder a.val
    · exact (wo _ ha).trans (agree a ha).symm
    · exact dite_eq_right ha
  have same : diagram h (Subtype.val : P → A) = diagram h f := eq_diagram rfl m
  have wf (a : P) : InOrder (f a) ↔ InOrder a.val := by
    rw [← inOrder_iff h f a, ← same]
    exact inOrder_iff h Subtype.val a
  have ord (a : S) : InOrder (w a) ↔ InOrder a.val := by
    rcases a.property.2 with p | o
    · exact (iff_of_eq (congrArg InOrder (old ⟨a.val,p⟩))).trans (wf _)
    · rw [wo a o]
      exact iff_of_true (mem _) o
  have wi : Function.Injective w := by
    intro a b eq
    have e : InOrder a.val ↔ InOrder b.val := by rw [← ord, ← ord, eq]
    by_cases ha : InOrder a.val
    · rw [wo a ha, wo b (e.mp ha)] at eq
      have hv := congrArg Subtype.val (inj eq)
      exact Subtype.ext hv
    let x : P := ⟨a.val, a.property.2.resolve_right ha⟩
    let y : P := ⟨b.val, b.property.2.resolve_right (mt e.mpr ha)⟩
    have xy : f x = f y := (old x).symm.trans (eq.trans (old y))
    exact Subtype.ext (congrArg (Subtype.val : P → A) (m.1 xy))
  have wl (a b : S) : Below (w a) (w b) ↔ Below a.val b.val := by
    have both (ha : InOrder a.val) (hb : InOrder b.val) :
        Below (w a) (w b) ↔ Below a.val b.val := by
      rw [wo a ha,wo b hb]
      exact lt _ _
    constructor
    · intro r
      obtain ⟨ha,hb⟩ := dst.order.typed _ _ r
      exact (both ((ord a).mp ha) ((ord b).mp hb)).mp r
    · intro r
      obtain ⟨ha,hb⟩ := src.order.typed _ _ r
      exact (both ha hb).mpr r
  have mw := match_add_orders src dst ps root (fun _ a => a.2) m old wi ord wl
  obtain ⟨g,mg,ag⟩ := dst.extend_many_same_order_on pos src fin sq
    (ManyPoints.closed_orders src root closed) closed keep (fun _ a o => ⟨a,.inr o⟩) mw
  exact ⟨g,mg,fun a => (ag ⟨_,ps a.property⟩).trans (old a),
    fun a ha => (ag ⟨_,a.property,.inr ha⟩).trans (wo _ ha)⟩

/-- S5 with a prescribed embedding of the whole order through h. -/
theorem Laws.extend_many_on (dst : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (fin : Q.Finite) (sub : P ⊆ Q)
    (root : ClosedThrough h P) (closed : ClosedThrough h Q) (keep : ∀ a ∈ Q, Retained h a)
    (m : (diagram h (Subtype.val : P → A)).Matches f)
    (ord : OrderMatchThrough h u)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = u ⟨a.val,ha⟩) :
    ∃ g : Q → M, (diagram h (Subtype.val : Q → A)).Matches g ∧
      (∀ a : P, g ⟨a.val, sub a.property⟩ = f a) ∧
      ∀ a : Q, ∀ ha : InOrder a.val, g a = u ⟨a.val,ha⟩ := by
  let e : {x : A // x ∈ Q ∧ InOrder x} ↪ {x : A // InOrder x} :=
    ⟨fun a => ⟨a.val,a.property.2⟩,
      fun _ _ eq => Subtype.ext (congrArg (Subtype.val : {x : A // InOrder x} → A) eq)⟩
  exact dst.extend_many_local pos src fin sub root closed keep m (ord.injective.comp e.injective)
    (fun _ => ord.mem _) (fun _ _ => ord.below _ _) agree

/-- Between models, the enlarged match again has closed image, so it
can serve as the root in the opposite direction. -/
theorem Laws.extend_many_in_models (dst : Laws M) (src : Laws A) (pos : 0 < h)
    (fin : Q.Finite) (sub : P ⊆ Q) (root : ClosedThrough h P) (closed : ClosedThrough h Q)
    (keep : ∀ a ∈ Q, Retained h a) (m : (diagram h (Subtype.val : P → A)).Matches f)
    (ord : OrderMatchThrough h u)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = u ⟨a.val,ha⟩) :
    ∃ g : Q → M, (diagram h (Subtype.val : Q → A)).Matches g ∧
      (∀ a : P, g ⟨a.val, sub a.property⟩ = f a) ∧
      (∀ a : Q, ∀ ha : InOrder a.val, g a = u ⟨a.val,ha⟩) ∧
      ClosedThrough h (Set.range g) := by
  have bounded := src.finiteLaws_through h
  obtain ⟨g,mg,old,orders⟩ := dst.extend_many_on pos bounded fin sub root closed keep m ord agree
  exact ⟨g,mg,old,orders,closed_range_of_match bounded dst closed mg⟩

open FiniteClosure in
/-- Enlarge a finite match in models by a finite family of retained
elements. The domain is the generated closure, and the image is closed
as well, ready for a move in the other direction. -/
theorem Laws.extend_many_closure (dst : Laws M) (src : Laws A) (pos : 0 < h)
    (fin : P.Finite) (root : ClosedThrough h P) (keep : ∀ a ∈ P, Retained h a)
    (m : (diagram h (Subtype.val : P → A)).Matches f) (ord : OrderMatchThrough h u)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = u ⟨a.val,ha⟩)
    {S : Set A} (fs : S.Finite) (seed : ∀ a ∈ S, Retained h a) :
    let D := carrier h (P ∪ S)
    ∃ g : D → M, (diagram h (Subtype.val : D → A)).Matches g ∧
      (∀ a : P, g ⟨a.val, subset_carrier h (P ∪ S) (.inl a.property)⟩ = f a) ∧
      (∀ a : D, ∀ ha : InOrder a.val, g a = u ⟨a.val,ha⟩) ∧
      ClosedThrough h (Set.range g) := by
  have typed : ∀ x ∈ P ∪ S, Retained h x := fun x hx => hx.elim (keep x) (seed x)
  have l := src.toLocalLaws
  exact dst.extend_many_in_models src pos (carrier_finite l h (fin.union fs))
    (Set.subset_union_left.trans (subset_carrier h (P ∪ S))) root (carrier_closed l h _)
    (carrier_retained l typed) m ord agree

/-- Realize an abstract finite structure over any closed root, with
all its order points prescribed. -/
theorem Laws.extend_many [Finite A] (dst : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (keep : ∀ a : A, Retained h a)
    (root : ClosedThrough h P) (m : (diagram h (Subtype.val : P → A)).Matches f)
    (ord : OrderMatchThrough h u)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = u ⟨a.val,ha⟩) :
    ∃ g : A → M, (diagram h (id : A → A)).Matches g ∧
      (∀ a : P, g a.val = f a) ∧ ∀ a : {x : A // InOrder x}, g a.val = u a := by
  obtain ⟨g,mg,old,orders⟩ := dst.extend_many_on pos src Set.finite_univ (Set.subset_univ P)
    root (closed_univ h) (fun a _ => keep a) m ord agree
  exact ⟨g ∘ intoUniv A,mg.restrict (intoUniv A),old,fun a => orders (intoUniv A a.val) a.property⟩

/-- The root may be enumerated by an arbitrary injection. -/
theorem Laws.extend_many_along [Finite A] {R : Type} (dst : Laws M) (pos : 0 < h)
    (src : FiniteLaws h A MapBlockLaws) (keep : ∀ a : A, Retained h a)
    {e : R → A} (inj : Function.Injective e) (root : ClosedThrough h (Set.range e))
    {v : R → M} (m : (diagram h e).Matches v) (ord : OrderMatchThrough h u)
    (agree : ∀ a : R, ∀ ha : InOrder (e a), v a = u ⟨e a,ha⟩) :
    ∃ g : A → M, (diagram h (id : A → A)).Matches g ∧
      (∀ a : R, g (e a) = v a) ∧ ∀ a : {x : A // InOrder x}, g a.val = u a := by
  obtain ⟨f,mf,eq⟩ := reindex_match inj m (g := (Subtype.val : Set.range e → A))
    Subtype.val_injective (by rw [Subtype.range_val])
  have agrees (a : Set.range e) (ha : InOrder a.val) : f a = u ⟨a.val,ha⟩ := by
    rcases a with ⟨_,b,rfl⟩
    exact (eq _ b rfl).trans (agree b ha)
  obtain ⟨g,mg,old,orders⟩ := dst.extend_many pos src keep root mf ord agrees
  exact ⟨g,mg,fun a => (old ⟨_,Set.mem_range_self a⟩).trans (eq _ a rfl),orders⟩

/-- S5 for an arbitrary closed inclusion presented by a literal finite
diagram and an embedding of its root indices. -/
theorem Diagram.extend_many {B R : Type} [Finite B] (D : Diagram B)
    (hs : D.symbols = unmarkedSymbols h) (model : M ⊨ theory) (pos : 0 < h)
    (e : R ↪ B) {v : R → M} (m : (D.restrict e).Matches v) :
    letI := D.model
    FiniteLaws h B MapBlockLaws → (∀ a : B, Retained h a) →
      ClosedThrough h (Set.range e) →
      ∀ u : {x : B // InOrder x} → M, OrderMatchThrough h u →
      (∀ a : R, ∀ ha : InOrder (e a), v a = u ⟨e a,ha⟩) →
      ∃ g : B → M, D.Matches g ∧ (∀ a : R, g (e a) = v a) ∧
        ∀ a : {x : B // InOrder x}, g a.val = u a := by
  let _ := D.model
  intro src keep closed u ord agree
  have root : D.restrict e = diagram h e :=
    congrArg (fun d : Diagram B => d.restrict e) (D.eq_restriction_id hs)
  rw [root] at m
  obtain ⟨g,mg,old,orders⟩ := ((model_iff M).mp model).extend_many_along pos src keep
    e.injective closed m ord agree
  exact ⟨g,(D.eq_restriction_id hs).symm ▸ mg,old,orders⟩

end VCSimpler.FO.Auxiliary
