module

public import VCSimpler.FO.AuxiliaryRelations

/-! # Turning a legal S5 request into a span

On the common part, both lists contain the old non-order points and
every prescribed order value. The induced root is closed on each side.
Adjoining just order values preserves closure, and only order membership
and comparison can have new true tuples. The paste then has room for
the new witness and a separate greatest order value.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Construction

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction ExtensionRequest

variable {A B : Type} [lang.Structure A] [lang.Structure B] {h H k : ℕ}
  {P Q : Set A}

namespace RequestPaste

open UnsignedCode

variable {x : A} {i : ℕ} (src : Frame H A) (root : ClosedThrough h P)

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

private theorem transport (le : h ≤ H) (n : ℕ) [NeZero n] (hn : n < h) :
    Confined P (transferSymbol n) := by
  intro t ht mem j
  obtain ⟨z,a,y,rfl⟩ := exists_transferPack n t
  obtain ⟨_,nz,_,input,_⟩ := (src.maps n (lt_of_lt_of_le hn le)).typed z a y ht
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

private theorem confined (le : h ≤ H) (s : Σ k, lang.Relations k) (hs : s ∈ unmarkedSymbols h)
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
  | i+2,.inr .transport => exact transport src root le (i+1) b

end RequestPaste

open RequestPaste in
/-- Enlarging a closed set solely by order elements leaves it closed.
The ambient frame may have more levels than the common part. -/
theorem Frame.closed_add_orders (src : Frame H A) (le : h ≤ H)
    (root : ClosedThrough h P) (sub : P ⊆ Q) (extra : ∀ a ∈ Q, a ∈ P ∨ InOrder a) :
    ClosedThrough h Q := by
  constructor
  · intro i hi a ha p par
    have old := node_mem src (extra _ ha) (src.nodes.parent_typed _ _ _ par).1
    exact sub (root.parent _ hi _ old _ par)
  · intro n nz hn z hz a ha y tr
    obtain ⟨_,nd,_,input,_⟩ := (src.maps n (lt_of_lt_of_le hn le)).typed z a y tr
    have pa : Set.range a ⊆ P := by
      rintro _ ⟨i,rfl⟩
      exact vertex_mem src (extra _ (ha (Set.mem_range_self i))) (input.2.1 i)
    exact (root.transfer n hn z (node_mem src (extra _ hz) nd) a pa y tr).trans sub
  · exact fun i hi x t => sub (root.threshold i hi x t)
  · intro i hi x hx y hy t s
    have ty := src.nodes.similarity_typed _ _ _ _ s
    exact sub (root.similarity i hi _ (node_mem src (extra _ hx) ty.1)
      _ (node_mem src (extra _ hy) ty.2.1) _ s)
  · intro i hi x hx y hy t w
    have ty := src.weights.typed _ _ _ _ w
    exact sub (root.weight i hi _ (vertex_mem src (extra _ hx) ty.1)
      _ (vertex_mem src (extra _ hy) ty.2.1) _ w)

namespace RequestPaste

variable {I U X : Type} {q : ExtensionRequest I U X}

/-- A placement of all universally quantified positions. The diagram
condition is imposed only on the original root. -/
structure Placement (h : ℕ) (q : ExtensionRequest I U X) (v : U ⊕ X → A) : Prop where
  frame : Frame h A
  le : q.height ≤ h
  ordered : q.Ordered (v ∘ Sum.inl)
  others : ∀ i, InSort (q.sort (.inl i)) (v (.inr i))
  matched : q.root.Matches (v ∘ Sum.map q.old id)

namespace Placement

variable {v : U ⊕ X → A} {w : U ⊕ X → B} (p : Placement h q v)

include p

private theorem nonorder (i : X) : ¬ InOrder (v (.inr i)) :=
  p.frame.order.disjoint _ .order (q.nonorder (.inl i)) _ (p.others i)

/-- Distinct order values cannot coincide with a node or vertex of the root. -/
theorem injective : Function.Injective v := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (p.ordered.1 e)
  · exact (p.nonorder j (e ▸ (show InOrder (v (.inl i)) from p.ordered.2.1 i))).elim
  · exact (p.nonorder i (e.symm ▸ (show InOrder (v (.inl j)) from p.ordered.2.1 j))).elim
  · have eq : (Sum.inr i : I ⊕ X) = Sum.inr j := p.matched.1 e
    exact congrArg Sum.inr (Sum.inr.inj eq)

/-- The induced root has total outputs. Uniqueness in the frame therefore
keeps each output, up to its possible listings, in the root. -/
theorem root_closed [Finite I] [Finite U] [Finite X] (legal : q.Legal MapBlockLaws) :
    ClosedThrough q.height (Set.range (v ∘ Sum.map q.old id)) := by
  have piece : Piece q.height (v ∘ Sum.map q.old id) := by
    refine ⟨p.matched.1,?_⟩
    rw [← eq_diagram legal.root_symbols p.matched]
    exact legal.root
  exact piece.closed p.frame p.le

private theorem extra (i : U ⊕ X) : v i ∈ Set.range (v ∘ Sum.map q.old id) ∨ InOrder (v i) := by
  cases i with
  | inl i => exact .inr (p.ordered.2.1 i)
  | inr i => exact .inl ⟨.inr i,rfl⟩

/-- The full parameter list is closed at the height of the request. -/
theorem closed [Finite I] [Finite U] [Finite X] (legal : q.Legal MapBlockLaws) :
    ClosedThrough q.height (Set.range v) := by
  apply p.frame.closed_add_orders p.le (p.root_closed legal) (Set.range_comp_subset_range _ _)
  rintro _ ⟨i,rfl⟩
  exact p.extra i

private theorem send_order (t : Placement k q w) (i : U ⊕ X) (o : InOrder (v i)) : InOrder (w i) := by
  cases i with
  | inl i => exact t.ordered.2.1 i
  | inr i => exact (p.nonorder i o).elim

private theorem send_lt (t : Placement k q w) (i j : U ⊕ X) (lt : Below (v i) (v j)) :
    Below (w i) (w j) := by
  obtain ⟨a,b⟩ := p.frame.order.typed _ _ lt
  rcases i with i|i
  · rcases j with j|j
    · exact (t.ordered.2.2.1 i j).mpr ((p.ordered.2.2.1 i j).mp lt)
    · exact (p.nonorder j b).elim
  · exact (p.nonorder i a).elim

variable [Finite I] [Finite U] [Finite X]

private theorem send (t : Placement k q w) (legal : q.Legal MapBlockLaws)
    (s : Σ n, lang.Relations n) (hs : s ∈ unmarkedSymbols q.height)
    (a : Fin s.1 → U ⊕ X) (rel : RelMap s.2 (v ∘ a)) : RelMap s.2 (w ∘ a) := by
  by_cases no : s = ⟨1,SortTag.order.symbol⟩
  · subst s
    change RelMap SortTag.order.symbol (v ∘ a) at rel
    change RelMap SortTag.order.symbol (w ∘ a)
    rw [show v ∘ a = ![v (a 0)] by funext i; fin_cases i; rfl] at rel
    rw [show w ∘ a = ![w (a 0)] by funext i; fin_cases i; rfl]
    exact p.send_order t _ rel
  by_cases nl : s = ⟨2,ltSymbol⟩
  · subst s
    change RelMap ltSymbol (v ∘ a) at rel
    change RelMap ltSymbol (w ∘ a)
    rw [show v ∘ a = ![v (a 0),v (a 1)] by funext i; fin_cases i <;> rfl] at rel
    rw [show w ∘ a = ![w (a 0),w (a 1)] by funext i; fin_cases i <;> rfl]
    exact p.send_lt t _ _ rel
  have mem := confined p.frame (p.root_closed legal) p.le s hs no nl (v ∘ a) rel
    (fun i => p.extra (a i))
  have old (i) : ∃ j : I ⊕ X, Sum.map q.old id j = a i := by
    obtain ⟨j,e⟩ := mem i
    exact ⟨j,p.injective e⟩
  choose b hb using old
  have sig : s ∈ q.root.symbols := legal.root_symbols.symm ▸ hs
  rw [← show Sum.map q.old id ∘ b = a from funext hb] at rel ⊢
  exact (t.matched.2 ⟨s,sig⟩ b).mpr ((p.matched.2 ⟨s,sig⟩ b).mp rel)

/-- On the full common list, every relation in the stock of the
request agrees, including negative instances with new order values. -/
theorem agree (t : Placement k q w) (legal : q.Legal MapBlockLaws)
    {n : ℕ} (r : lang.Relations n) (hr : ⟨n,r⟩ ∈ unmarkedSymbols q.height)
    (a : Fin n → U ⊕ X) : RelMap r (v ∘ a) ↔ RelMap r (w ∘ a) :=
  ⟨p.send t legal _ hr a,t.send p legal _ hr a⟩

end Placement

variable [Finite I] [Finite U] [Finite X]

/-- The full diagram itself supplies the right finite structure. -/
theorem good (legal : q.Legal MapBlockLaws) :
    letI := q.full.model
    Good q.height ((U ⊕ X) ⊕ Unit) := by
  let _ := q.full.model
  refine ⟨legal.full,?_,fun _ _ hr => Diagram.symbol_mem legal.symbols hr⟩
  intro a
  cases eq : q.sortAt a with
  | order => exact .inl ((legal.sort_iff .order a).mpr eq.symm)
  | nodes i =>
    have n : Node i a := (legal.sort_iff (.nodes i) a).mpr eq.symm
    exact .inr (.inl ⟨i,Diagram.node_bound legal.symbols n,n⟩)
  | vertices i =>
    have v : Vertex i a := (legal.sort_iff (.vertices i) a).mpr eq.symm
    exact .inr (.inr ⟨i,Diagram.vertex_bound legal.symbols v,v⟩)

private theorem right (legal : q.Legal MapBlockLaws) :
    letI := q.full.model
    Placement q.height q (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit) := by
  let _ := q.full.model
  exact ⟨(good legal).frame,le_rfl,legal.ordered,fun i => legal.sorts (.inl i),
    q.full.matches_id.restrict q.rootInclusion⟩

omit [Finite I] [Finite U] [Finite X] in
private theorem left (L : Good h A) (le : q.height ≤ h)
    {u : U → A} {x : X → A} (ord : q.Ordered u)
    (sorts : ∀ i, InSort (q.sort (.inl i)) (x i))
    (m : q.root.Matches (Sum.elim (u ∘ q.old) x)) :
    Placement h q (Sum.elim u x) := by
  refine ⟨L.frame,le,ord,sorts,?_⟩
  rw [show Sum.elim u x ∘ Sum.map q.old id = Sum.elim (u ∘ q.old) x by
    funext i; cases i <;> rfl]
  exact m

/-- The outside option is reserved for the new largest order value.
The inside option is reserved for the new non-order point. -/
def base (a : A) : Option (Option A) := some (some a)

/-- Map the parameters into the left side and the witness to `some none`. -/
def request (v : U ⊕ X → A) : (U ⊕ X) ⊕ Unit → Option (Option A) :=
  Sum.elim (base ∘ v) (fun _ => some none)

omit [lang.Structure A] in
private theorem base_injective : Function.Injective (base : A → Option (Option A)) :=
  fun _ _ e => Option.some.inj (Option.some.inj e)

omit [Finite I] [Finite U] [Finite X] [lang.Structure A] in
private theorem overlap_left (v : U ⊕ X → A) :
    base ⁻¹' Set.range (request v) = Set.range v := by
  ext a
  constructor
  · rintro ⟨i|i,e⟩
    · exact ⟨i,base_injective e⟩
    · cases e
  · rintro ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩

omit [Finite I] [Finite U] [Finite X] [lang.Structure A] in
private theorem overlap_right (v : U ⊕ X → A) :
    request v ⁻¹' Set.range base = Set.range (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit) := by
  ext i
  cases i with
  | inl i => exact iff_of_true ⟨v i,rfl⟩ ⟨i,rfl⟩
  | inr i =>
    constructor
    · rintro ⟨a,e⟩
      cases e
    · rintro ⟨a,e⟩
      cases e

/-- Place the requested full diagram next to the ambient finite structure.
The only point of the right side outside the left is the requested witness. -/
theorem span (L : Good h A) (legal : q.Legal MapBlockLaws) (le : q.height ≤ h)
    {u : U → A} {x : X → A} (ord : q.Ordered u)
    (sorts : ∀ i, InSort (q.sort (.inl i)) (x i))
    (m : q.root.Matches (Sum.elim (u ∘ q.old) x)) :
    letI := q.full.model
    Span h q.height base (request (Sum.elim u x)) none := by
  let _ := q.full.model
  let v := Sum.elim u x
  have p : Placement h q v := left L le ord sorts m
  have t := right legal
  have fresh (b : (U ⊕ X) ⊕ Unit) (out : request v b ∉ Set.range base) :
      b = .inr () := by
    rcases b with i|⟨⟩
    · exact (out ⟨v i,rfl⟩).elim
    · rfl
  refine ⟨L,good legal,le,base_injective,?_,?_,?_,?_,?_,
    fun b c hb hc => (fresh b hb).trans (fresh c hc).symm,?_,?_,?_⟩
  · rintro (i|⟨⟩) (j|⟨⟩) eq
    · exact congrArg Sum.inl (p.injective (base_injective eq))
    · cases eq
    · cases eq
    · rfl
  · rintro (_|(_|a))
    · exact .inr (.inr rfl)
    · exact .inr (.inl ⟨.inr (),rfl⟩)
    · exact .inl ⟨a,rfl⟩
  · rintro ⟨a,e⟩
    cases e
  · rintro ⟨a|a,e⟩ <;> cases e
  · intro b o
    by_contra out
    rw [fresh b out] at o
    exact q.nonorder (.inr ()) ((legal.sort_iff .order _).mp o).symm
  · rw [overlap_left]
    exact p.closed legal
  · rw [overlap_right]
    exact t.closed legal
  · intro n r hr a b eq
    have common (j : Fin n) : ∃ i : U ⊕ X, b j = Sum.inl i := by
      have e : base (a j) = request v (b j) := congrFun eq j
      cases hbj : b j with
      | inl i => exact ⟨i,rfl⟩
      | inr i => rw [hbj] at e; cases e
    choose y hy using common
    have be : b = Sum.inl ∘ y := funext hy
    rw [be] at eq ⊢
    have ae : a = v ∘ y := funext fun j => base_injective (congrFun eq j)
    rw [ae]
    exact p.agree t legal r hr y

end RequestPaste

open RequestPaste in
/-- A finite paste realizes each legal one-point request over the
given placement, by an embedding on all symbols of the ambient side. -/
theorem amalgamation_of_paste (step : PasteExists) : Amalgamation := by
  intro h A finA strA L I U X finI finU finX q legal le u x ord sorts m
  let _ := q.full.model
  obtain ⟨str,G,P⟩ := step (span L legal le ord sorts m)
  let e : A ↪[lang] Option (Option A) :=
    { toFun := base
      inj' := P.fi
      map_fun' := fun {_} symbol => nomatch symbol
      map_rel' := fun r a => P.atLeft r a }
  have mg : q.full.Matches (request (Sum.elim u x)) := by
    refine ⟨P.gi,fun s t => ?_⟩
    have hr : s.val ∈ unmarkedSymbols q.height := legal.symbols ▸ s.property
    exact (P.atRight s.val.2 t hr).trans (q.full.matches_id.2 s t)
  refine ⟨Option (Option A),inferInstance,str,G,e,some none,?_,?_⟩
  · exact mg.inSort (legal.sorts (.inr ()))
  · have eq : Sum.elim (Sum.elim (e ∘ u) (e ∘ x)) (fun _ : Unit => some none) =
        request (Sum.elim u x) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    rw [eq]
    exact mg

end VCSimpler.FO.Auxiliary.Construction
