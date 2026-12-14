module

public import VCSimpler.FO.AuxiliaryComparison

/-! # Exceptional matching by comparison paths

For each finite enlargement we choose a common high level and cap,
temporarily match copies of the comparison paths, and forget them
after applying S5. The order isomorphism stays fixed throughout.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language
open Restriction Comparison

namespace Exceptional

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {h m : ℕ} {S : Set M} {T : Set N}

/-- The cap and path needed to read the values of the selected nodes. -/
structure Control (A : Laws M) (S : Set M) (h m : ℕ) (z : ℕ → M) (d : OrderPoint M) : Prop where
  path : Clone.Path h z
  projected : ∀ i ≤ h, Projected i m (z i)
  near : ∀ i ≤ h, NearLevel M i → Near i (z i)
  high : ∀ x ∈ S, ∀ i t, HasCutValue A.order i x t → Below t (A.order.value (m+1))
  cap : A.order.value (m+1) = d.val ∨ Below (A.order.value (m+1)) d.val
  upper : ¬ A.order.Cofinal → ∀ k, Below (A.order.value k) d.val
  small : ∀ i ≤ h, ∀ x ∈ S, Near i x → ∀ t, Similarity i (z i) x t → ¬ Below t d.val

private theorem low_upper (o : OrderLaws M) (bad : ¬ o.Cofinal) (F : Set M) (fin : F.Finite) :
    ∃ d : OrderPoint M, (∀ k, Below (o.value k) d.val) ∧
      ∀ t ∈ F, (∀ k, Below (o.value k) t) → ¬ Below t d.val := by
  induction F, fin using Set.Finite.induction_on with
  | empty =>
    unfold OrderLaws.Cofinal at bad
    simp only [not_forall, not_exists, not_not] at bad
    obtain ⟨x, ox, up⟩ := bad
    exact ⟨⟨x,ox⟩,up,fun _ h => h.elim⟩
  | @insert x F _ _ ih =>
    obtain ⟨d,u,low⟩ := ih
    by_cases hx : (∀ k, Below (o.value k) x) ∧ Below x d.val
    · refine ⟨⟨x,(o.typed _ _ hx.2).1⟩,hx.1,?_⟩
      rintro t (rfl | ht) above
      · exact o.irrefl _
      · exact fun lt => low t ht above (o.trans _ _ _ lt hx.2)
    · refine ⟨d,u,?_⟩
      rintro t (rfl | ht) above
      · exact fun lt => hx ⟨above,lt⟩
      · exact low t ht above

private theorem above_iff {o : OrderLaws M} {p : OrderLaws N} (e : ThresholdIso o p)
    (d : OrderPoint M) (k : ℕ) : Below (p.value k) (e.toEquiv d).val ↔ Below (o.value k) d.val := by
  have a := e.below_iff (o.point k) d
  rw [e.map_point] at a
  exact a

private theorem both_caps (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (m : ℕ) (fin : S.Finite) (ft : T.Finite) :
    ∃ d : OrderPoint M,
      (A.order.value (m+1) = d.val ∨ Below (A.order.value (m+1)) d.val) ∧
      (¬ A.order.Cofinal → ∀ k, Below (A.order.value k) d.val) ∧
      (∀ t ∈ S, (∀ k, Below (A.order.value k) t) → ¬ Below t d.val) ∧
      (∀ t ∈ T, (∀ k, Below (B.order.value k) t) → ¬ Below t (e.toEquiv d).val) := by
  by_cases co : A.order.Cofinal
  · refine ⟨A.order.point (m+1),.inl rfl,fun h => (h co).elim,?_,?_⟩
    · exact fun t _ u lt => A.order.irrefl _ (A.order.trans _ _ _ lt (u (m+1)))
    · rw [e.map_point]
      exact fun t _ u lt => B.order.irrefl _ (B.order.trans _ _ _ lt (u (m+1)))
  let U := {x : OrderPoint N | x.val ∈ T}
  have fu : U.Finite := ft.preimage Subtype.val_injective.injOn
  let r (x : OrderPoint N) := (e.toEquiv.symm x).val
  obtain ⟨d,up,lo⟩ := low_upper A.order co _ (fin.union (fu.image r))
  refine ⟨d,.inr (up _),fun _ => up,fun t ht => lo t (.inl ht),?_⟩
  intro t ht high lt
  let x : OrderPoint N := ⟨t,(B.order.typed _ _ lt).1⟩
  have low := lo (r x) (.inr ⟨x,ht,rfl⟩) (fun k =>
    (above_iff e.symm x k).mpr (high k))
  apply low
  apply (e.below_iff (e.toEquiv.symm x) d).mp
  rw [Equiv.apply_symm_apply]
  exact lt

private theorem support (A : Laws M) (fin : S.Finite) (z : ℕ → M) (h : ℕ) :
    ∃ F : Set M, F.Finite ∧ ∀ i ≤ h, ∀ x ∈ S, ∀ t, Similarity i (z i) x t → t ∈ F := by
  let D := S ∪ Set.range (fun j : Fin (h+1) => z j.val)
  refine ⟨FiniteClosure.orderValues (h+1) D ∅,
    FiniteClosure.orderValues_finite A.toLocalLaws _ (fin.union (Set.finite_range _))
      Set.finite_empty, ?_⟩
  intro i hi x hx t s
  exact .inr (.inl ⟨i,Nat.lt_succ_of_le hi,z i,.inr ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩,
    x,.inl hx,s⟩)

/-- The cap is a named threshold in the cofinal case and otherwise a
common upper bound below all relevant near similarities on both sides. -/
theorem prepare (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (h : ℕ) (fin : S.Finite) (ft : T.Finite) :
    ∃ (m : ℕ) (z : ℕ → M) (u : ℕ → N) (d : OrderPoint M),
      h < m ∧ Control A S h m z d ∧ Control B T h m u (e.toEquiv d) := by
  obtain ⟨k,hk,ka⟩ := exists_level_above_cutValues A.order A.nodes A.marks fin h
  obtain ⟨l,hl,lb⟩ := exists_level_above_cutValues B.order B.nodes B.marks ft h
  let m := max k l
  have hm : h < m := lt_of_lt_of_le hk (le_max_left _ _)
  obtain ⟨z,p,za⟩ := markedThrough_near A.nodes A.marks m
  obtain ⟨u,q,ub⟩ := markedThrough_near B.nodes B.marks m
  obtain ⟨F,ff,sa⟩ := support A fin z h
  obtain ⟨G,fg,sb⟩ := support B ft u h
  obtain ⟨d,cd,ud,la,lo⟩ := both_caps A B e m ff fg
  have na (i) (hi : i ≤ h) := za i (hi.trans hm.le)
  have nb (i) (hi : i ≤ h) := ub i (hi.trans hm.le)
  refine ⟨m,z,u,d,hm,⟨?_,?_,na,?_,cd,ud,?_⟩,⟨?_,?_,nb,?_,?_,?_,?_⟩⟩
  · exact ⟨fun i hi => A.marks.typed _ _ (p.marked i (hi.trans hm.le)),
      fun i hi => p.parent i (hi.trans hm)⟩
  · exact fun i hi => ⟨_,p.marked m le_rfl,p.ancestor A.marks (hi.trans hm.le) le_rfl⟩
  · exact fun x hx i t v => (ka m (le_max_left _ _) x hx i t v).2
  · intro i hi x hx a t s
    exact la t (sa i hi x hx t s)
      ((na i hi ⟨x,a⟩).similarity_upper a A.order A.nodes A.marks s)
  · exact ⟨fun i hi => B.marks.typed _ _ (q.marked i (hi.trans hm.le)),
      fun i hi => q.parent i (hi.trans hm)⟩
  · exact fun i hi => ⟨_,q.marked m le_rfl,q.ancestor B.marks (hi.trans hm.le) le_rfl⟩
  · exact fun x hx i t v => (lb m (le_max_right _ _) x hx i t v).2
  · rcases cd with eq | lt
    · have eq' : A.order.point (m+1) = d := Subtype.ext eq
      rw [← eq', e.map_point]
      exact .inl rfl
    · exact .inr ((above_iff e d _).mpr lt)
  · exact fun bad j => (above_iff e d j).mpr (ud (mt e.cofinal_iff.mp bad) j)
  · intro i hi x hx a t s
    exact lo t (sb i hi x hx t s)
      ((nb i hi ⟨x,a⟩).similarity_upper a B.order B.nodes B.marks s)

variable {A : Laws M} {B : Laws N} {z : ℕ → M} {u : ℕ → N}
  {d : OrderPoint M} {i : ℕ} {x : M}

namespace Control

variable (c : Control A S h m z d)
include c

theorem floor (t : M) (ht : Threshold 0 t) : ¬ Below d.val t := by
  rw [(A.order.threshold_iff _ _).mp ht]
  have lo := A.order.value_lt (Nat.succ_pos m)
  have lt : Below (A.order.value 0) d.val :=
    c.cap.elim (fun eq => eq ▸ lo) (A.order.trans _ _ _ lo)
  exact fun l => A.order.irrefl _ (A.order.trans _ _ _ l lt)

theorem near_cut (hi : i ≤ h) (hx : x ∈ S) (nx : Near i x) :
    Clone.Cut i (z i) d.val x d.val := by
  by_cases eq : z i = x
  · rw [← eq]
    exact .center
  obtain ⟨t,s⟩ := (A.nodes.similarity _ _ _ (c.path.node i hi) nx.node eq).exists
  exact .high s (c.small i hi x hx nx t s)

theorem finite_cut (hi : i ≤ h) (hx : x ∈ S) {t : M} (v : HasCutValue A.order i x t) :
    Clone.Cut i (z i) d.val x t := by
  have lt := c.high x hx i t v
  exact .low (A.nodes.symm _ _ _ _ (v.similarity A.nodes A.marks (c.projected i hi) lt))
    (c.cap.elim (fun eq => eq ▸ lt) (A.order.trans _ _ _ lt))

theorem copy_projected {y : M} (hi : i ≤ h) (s : Similarity i y (z i) d.val) :
    Projected i m y :=
  (c.projected i hi).of_mem_ball A.order A.nodes A.marks A.childSupply
    ⟨(A.nodes.similarity_typed _ _ _ _ s).1,
      .inr ⟨_,A.nodes.symm _ _ _ _ s,c.cap⟩⟩

theorem copy_near {y : M} (hi : i ≤ h) (s : Similarity i y (z i) d.val)
    (bad : ¬ A.order.Cofinal) (near : NearLevel M i) : Near i y :=
  ((c.near i hi near).ball_iff A.order A.nodes A.marks A.childSupply y).mpr
    ⟨(A.nodes.similarity_typed _ _ _ _ s).1,
      .inr ⟨_,A.nodes.symm _ _ _ _ s,c.upper bad⟩⟩

/-- A common cutoff turns agreement of r into agreement of all the
mixed similarity atoms. No assumptions on the order status of t are
needed for the negative instances. -/
theorem compare_cut (e : ThresholdIso A.order B.order) (b : Control B T h m u (e.toEquiv d))
    {y : N} (hi : i ≤ h) (hx : x ∈ S) (hy : y ∈ T) (ag : CutAgreement e i x y)
    {t : M} {s : N} (eq : ∀ a : OrderPoint M, t = a.val ↔ s = (e.toEquiv a).val) :
    Clone.Cut i (z i) d.val x t ↔ Clone.Cut i (u i) (e.toEquiv d).val y s := by
  have aux (a : OrderPoint M) (l : Clone.Cut i (z i) d.val x a.val)
      (r : Clone.Cut i (u i) (e.toEquiv d).val y (e.toEquiv a).val) :
      Clone.Cut i (z i) d.val x t ↔ Clone.Cut i (u i) (e.toEquiv d).val y s :=
    ⟨fun v => ((eq a).mp (v.unique l A.nodes)).symm ▸ r,
      fun w => ((eq a).mpr (w.unique r B.nodes)).symm ▸ l⟩
  rcases ag with ⟨l,r⟩ | ⟨a,l,r⟩
  · exact aux d (c.near_cut hi hx l) (b.near_cut hi hy r)
  · exact aux a (c.finite_cut hi hx l) (b.finite_cut hi hy r)

end Control

/-- A closed root, matched over the fixed order, with its values r. -/
structure Match (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (h : ℕ) (P : Set M) (f : P → N) : Prop where
  closed : ClosedThrough (h+1) P
  matched : (diagram (h+1) (Subtype.val : P → M)).Matches f
  orders : ∀ a : P, ∀ ha : InOrder a.val, f a = (e.toEquiv ⟨a.val,ha⟩).val
  cuts : ∀ a : P, ∀ i ≤ h, Node i a.val → CutAgreement e i a.val (f a)

variable {e : ThresholdIso A.order B.order} {P Q : Set M} {f : P → N}

namespace Match

theorem order_eq (r : Match A B e h P f) (x : P) (a : OrderPoint M) :
    x.val = a.val ↔ f x = (e.toEquiv a).val := by
  have mem : InOrder (f x) ↔ InOrder x.val := by
    rw [← Restriction.inOrder_iff (h+1) f x, ← eq_diagram rfl r.matched]
    exact Restriction.inOrder_iff _ _ _
  constructor
  · intro eq
    have hx : InOrder x.val := eq.symm ▸ a.property
    rw [r.orders x hx, show (⟨x.val,hx⟩ : OrderPoint M) = a from Subtype.ext eq]
  · intro eq
    have hx := mem.mp (eq.symm ▸ (e.toEquiv a).property)
    rw [r.orders x hx] at eq
    exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext eq))

/-- Before adjoining the copies, enlarge only the order part of the
old match. All these new values are prescribed by e. -/
theorem add_orders (r : Match A B e h P f) (fin : Q.Finite) (sub : P ⊆ Q)
    (cl : ClosedThrough (h+1) Q) (keep : ∀ x ∈ Q, Retained (h+1) x) :
    let R := {x | x ∈ Q ∧ (x ∈ P ∨ InOrder x)}
    ∃ g : R → N, Match A B e h R g ∧ ∀ x : P, g ⟨x.val,sub x.property,.inl x.property⟩ = f x := by
  let R := {x | x ∈ Q ∧ (x ∈ P ∨ InOrder x)}
  have sr : P ⊆ R := fun _ hx => ⟨sub hx,.inl hx⟩
  have cr : ClosedThrough (h+1) R :=
    ManyPoints.closed_orders (A.finiteLaws_through _) r.closed cl
  obtain ⟨g,mg,old,orders,_⟩ := B.extend_many_in_models A (Nat.succ_pos h)
    (fin.subset (show R ⊆ Q from fun _ hx => hx.1)) sr r.closed cr
    (fun x hx => keep x hx.1) r.matched (e.orderMatchThrough _) r.orders
  refine ⟨g,⟨cr,mg,orders,?_⟩,old⟩
  intro x i hi nx
  have xp := x.property.2.resolve_right (A.order.disjoint (.nodes i) .order (by simp) _ nx)
  have eq : g x = f ⟨x.val,xp⟩ := old ⟨x.val,xp⟩
  rw [eq]
  exact r.cuts ⟨x.val,xp⟩ i hi nx

end Match

/-- Realize both comparison paths and match them over P. The larger
set Q already contains the original path and cap on the source side.
Every order point of Q has been put into P in advance. -/
theorem Match.with_copies (r : Match A B e h P f)
    (fin : Q.Finite) (sub : P ⊆ Q) (cl : ClosedThrough (h+1) Q)
    (keep : ∀ x ∈ Q, Retained (h+1) x) (ord : ∀ t ∈ Q, InOrder t → t ∈ P)
    (c : Control A S h m z d) (b : Control B T h m u (e.toEquiv d))
    (onNodes : ∀ x : P, ∀ i ≤ h, Node i x.val → x.val ∈ S ∧ f x ∈ T)
    (cap : d.val ∈ Q) (path : ∀ i ≤ h, z i ∈ Q) :
    ∃ (X : Set M) (inc : Q ⊆ X) (g : X → N), ClosedThrough (h+1) X ∧
      (diagram (h+1) (Subtype.val : X → M)).Matches g ∧
      (∀ x : X, ∀ hx : InOrder x.val, g x = (e.toEquiv ⟨x.val,hx⟩).val) ∧
      (∀ x : P, g ⟨x.val,inc (sub x.property)⟩ = f x) ∧
      ∀ i ≤ h, ∃ y : X, Similarity i y.val (z i) d.val ∧
        Similarity i (g y) (u i) (e.toEquiv d).val := by
  let L : Clone.Finite.Parameters M h := ⟨z,d.val⟩
  let R : Clone.Finite.Parameters N h := ⟨u,(e.toEquiv d).val⟩
  let a : P → M := Subtype.val
  let v : Q → M := Subtype.val
  have fa : (Set.range a).Finite := by
    rw [show Set.range a = P from Subtype.range_val]
    exact fin.subset sub
  have fv : (Set.range v).Finite := by
    rw [show Set.range v = Q from Subtype.range_val]
    exact fin
  let _ : _root_.Finite P := (fin.subset sub).to_subtype
  let _ : _root_.Finite Q := fin.to_subtype
  have same : diagram (h+1) a = diagram (h+1) f := eq_diagram rfl r.matched
  have kf (x : P) : Retained (h+1) (f x) := by
    rw [← retained_iff (h+1) f x, ← same]
    exact (retained_iff _ a _).mpr (keep _ (sub x.property))
  obtain ⟨w,cw,sw⟩ := copy_over L A c.path d.property c.floor fv
    Subtype.val_injective (fun x => keep _ x.property)
  obtain ⟨w',cv,sv⟩ := copy_over R B b.path (e.toEquiv d).property b.floor
    (Set.finite_range f) r.matched.1 kf
  have cp : Copied L a w := cw.restrict L Subtype.val_injective (by
    rw [show Set.range a = P from Subtype.range_val]
    exact sub)
  have old : ClosedThrough (h+1) (Set.range a) := by
    rw [show Set.range a = P from Subtype.range_val]
    exact r.closed
  have cuts (i) (hi : i ≤ h) (x t : P) :
      Clone.Cut i (z i) d.val (a x) (a t) ↔
        Clone.Cut i (u i) (e.toEquiv d).val (f x) (f t) := by
    by_cases nx : Node i x.val
    · obtain ⟨xs,xt⟩ := onNodes x i hi nx
      exact c.compare_cut e b hi xs xt (r.cuts x i hi nx) (r.order_eq t)
    refine iff_of_false (fun cut => nx (cut.typed A.nodes (c.path.node i hi) d.property).1) ?_
    intro cut
    have nf := (cut.typed B.nodes (b.path.node i hi) (e.toEquiv d).property).1
    have nd := (Restriction.node_iff (h+1) f i x).mpr ⟨Nat.lt_succ_of_le hi,nf⟩
    rw [← same] at nd
    exact nx ((Restriction.node_iff _ a _ _).mp nd).2
  let l := Sum.elim a w
  let t := Sum.elim f w'
  let base := Set.range l
  let X := Set.range (Sum.elim v w)
  have ml : (diagram (h+1) l).Matches t :=
    Comparison.compare L R A B c.path b.path old same Subtype.val_injective r.matched.1 cuts cp cv
  have baseClosed : ClosedThrough (h+1) base := by
    apply cp.closed L A c.path d.property c.floor old
    rw [show Set.range a = P from Subtype.range_val]
    intro i hi x hx s cut
    exact ord _ (cut_mem L cl cap path i hi x (sub hx) s cut)
      (cut.typed A.nodes (c.path.node _ hi) d.property).2
  have cx : ClosedThrough (h+1) X := by
    apply cw.closed L A c.path d.property c.floor
    · rw [show Set.range v = Q from Subtype.range_val]
      exact cl
    · rw [show Set.range v = Q from Subtype.range_val]
      exact cut_mem L cl cap path
  have inc : Q ⊆ X := fun x hx => ⟨.inl ⟨x,hx⟩, rfl⟩
  have sb : base ⊆ X := by
    rintro _ ⟨x|j,rfl⟩
    · exact inc (sub x.property)
    · exact ⟨.inr j,rfl⟩
  have kx : ∀ x ∈ X, Retained (h+1) x := by
    rintro _ ⟨x|j,rfl⟩
    · exact keep _ x.property
    · exact .inr (.inl ⟨_,j.isLt,(A.nodes.similarity_typed _ _ _ _ (sw j)).1⟩)
  obtain ⟨k,mk,fix⟩ := reindex_match cp.1 ml (g := (Subtype.val : base → M))
    Subtype.val_injective (by rw [Subtype.range_val])
  have agree (x : base) (hx : InOrder x.val) : k x = (e.toEquiv ⟨x.val,hx⟩).val := by
    rcases x with ⟨_,y|j,rfl⟩
    · exact (fix _ (.inl y) rfl).trans (r.orders y hx)
    · exact (A.order.disjoint (.nodes j.val) .order (by simp) _
        (A.nodes.similarity_typed _ _ _ _ (sw j)).1 hx).elim
  obtain ⟨g,mg,ag,orders,_⟩ := B.extend_many_in_models A (Nat.succ_pos h)
    (show X.Finite from Set.finite_range _) sb baseClosed cx kx mk (e.orderMatchThrough _) agree
  have ext (j) : g ⟨l j,sb (Set.mem_range_self _)⟩ = t j :=
    (ag ⟨l j,Set.mem_range_self j⟩).trans (fix _ j rfl)
  refine ⟨X,inc,g,cx,mg,orders,fun x => ext (.inl x),?_⟩
  intro i hi
  let j : Fin (h+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  refine ⟨⟨l (.inr j),sb (Set.mem_range_self _)⟩,sw j,?_⟩
  rw [ext]
  exact sv j


/-- Extend a closed match over an arbitrary finite enlargement. In the
cofinal case the root must already contain the near nodes of the retained
levels. With bounded thresholds the comparison copies supply these. -/
theorem Match.extend (r : Match A B e h P f)
    (fin : Q.Finite) (sub : P ⊆ Q) (cl : ClosedThrough (h+1) Q)
    (keep : ∀ x ∈ Q, Retained (h+1) x)
    (levels : ∀ i, NearLevel M i → NearLevel N i)
    (fixed : A.order.Cofinal → ∀ i ≤ h, NearLevel M i → ∃ x : P, Near i x.val) :
    ∃ g : Q → N, Match A B e h Q g ∧ ∀ x : P, g ⟨x.val,sub x.property⟩ = f x := by
  let _ : _root_.Finite P := (fin.subset sub).to_subtype
  obtain ⟨m,z,u,d,_,c,b⟩ := prepare A B e h fin (Set.finite_range f)
  let v : Fin (h+1) → M := fun j => z j.val
  let F := insert d.val (Q ∪ Set.range v)
  let D := FiniteClosure.carrier (h+1) F
  have sf : F ⊆ D := FiniteClosure.subset_carrier _ _
  have qd : Q ⊆ D := fun _ hx => sf (.inr (.inl hx))
  have fd : D.Finite := FiniteClosure.carrier_finite A.toLocalLaws _
    ((fin.union (Set.finite_range v)).insert _)
  have cd : ClosedThrough (h+1) D := FiniteClosure.carrier_closed A.toLocalLaws _ _
  have kd : ∀ x ∈ D, Retained (h+1) x := by
    apply FiniteClosure.carrier_retained A.toLocalLaws
    rintro _ (rfl | hx | ⟨j,rfl⟩)
    · exact .inl d.property
    · exact keep _ hx
    · exact .inr (.inl ⟨_,j.isLt,c.path.node _ (Nat.le_of_lt_succ j.isLt)⟩)
  let R := {x | x ∈ D ∧ (x ∈ P ∨ InOrder x)}
  have rd : R ⊆ D := fun _ hx => hx.1
  obtain ⟨g,rg,old⟩ := r.add_orders fd (sub.trans qd) cd kd
  have onNodes (x : R) (i) (_ : i ≤ h) (n : Node i x.val) :
      x.val ∈ Q ∧ g x ∈ Set.range f := by
    have xp := x.property.2.resolve_right (A.order.disjoint (.nodes i) .order (by simp) _ n)
    exact ⟨sub xp,⟨⟨x.val,xp⟩,(old ⟨x.val,xp⟩).symm⟩⟩
  obtain ⟨X,dx,k,cx,mk,ord,fix,copy⟩ := rg.with_copies fd rd cd kd
    (fun _ ht ho => ⟨ht,.inr ho⟩) c b onNodes (sf (.inl rfl))
    (fun i hi => sf (.inr (.inr ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩)))
  let inc : Q ↪ X := ⟨fun x => ⟨x.val,dx (qd x.property)⟩,
    fun _ _ eq => Subtype.ext (congrArg (Subtype.val : X → M) eq)⟩
  let j (x : P) : X := ⟨x.val,dx (qd (sub x.property))⟩
  have kept (x : P) : k (j x) = f x :=
    (fix ⟨x.val,qd (sub x.property),.inl x.property⟩).trans (old x)
  refine ⟨k ∘ inc,⟨cl, mk.restrict inc,fun x => ord (inc x),?_⟩,kept⟩
  intro x i hi nx
  obtain ⟨y,sy,ty⟩ := copy i hi
  refine cutAgreement_of_center A B e cx mk ord (Nat.lt_succ_of_le hi) (inc x) y nx
    (c.copy_projected hi sy) (b.copy_projected hi ty) ?_ (c.high _ x.property i)
  intro near
  by_cases co : A.order.Cofinal
  · obtain ⟨a,na⟩ := fixed co i hi ⟨x.val,near⟩
    have nb := ((r.cuts a i hi na.node).near_iff A B).mp na
    exact ⟨j a,na,(kept a).symm ▸ nb⟩
  · have na := c.copy_near hi sy co ⟨x.val,near⟩
    have nb := b.copy_near hi ty (mt e.cofinal_iff.mpr co) (levels i ⟨x.val,near⟩)
    exact ⟨y,na,nb⟩



open FirstOrder.Language.Structure UnsignedCode

private theorem node_lt (A : Laws M) (k : Retained h x) (n : Node i x) : i < h := by
  rcases k with o | ⟨j,hj,v⟩ | ⟨j,_,v⟩
  · exact (A.order.disjoint (.nodes i) .order (by simp) x n o).elim
  · by_contra bad
    exact A.order.disjoint (.nodes i) (.nodes j) (by simp; omega) x n v
  · exact (A.order.disjoint (.nodes i) (.vertices j) (by simp) x n v).elim

private theorem vertex_lt (A : Laws M) (k : Retained h x) (n : Vertex i x) : i < h := by
  rcases k with o | ⟨j,_,v⟩ | ⟨j,hj,v⟩
  · exact (A.order.disjoint (.vertices i) .order (by simp) x n o).elim
  · exact (A.order.disjoint (.vertices i) (.nodes j) (by simp) x n v).elim
  · by_contra bad
    exact A.order.disjoint (.vertices i) (.vertices j) (by simp; omega) x n v

private theorem low_symbol (A : Laws M) (s : Σ k, lang.Relations k)
    (um : Unmarked s.2.val.1 s.2.val.2)
    (high : h < s.2.val.1) (t : Fin s.1 → M) (keep : ∀ j, Retained h (t j))
    (rel : RelMap s.2 t) : ∃ i, s = ⟨1,thresholdSymbol i⟩ := by
  have nodes (i : ℕ) (hi : h < i+1) (a : Fin 1 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (SortTag.nodes i).symbol a) : False := by
    rw [show a = ![a 0] by funext j; fin_cases j; rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi)) (node_lt A (k 0) (i := i) v)
  have vertices (i : ℕ) (hi : h < i+1) (a : Fin 1 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (SortTag.vertices i).symbol a) : False := by
    rw [show a = ![a 0] by funext j; fin_cases j; rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi)) (vertex_lt A (k 0) (i := i) v)
  have sim (i : ℕ) (hi : h < i+1) (a : Fin 3 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (similaritySymbol i) a) : False := by
    rw [show a = ![a 0,a 1,a 2] by funext j; fin_cases j <;> rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi))
      (node_lt A (k 0) (A.nodes.similarity_typed i (a 0) (a 1) (a 2) v).1)
  have wt (i : ℕ) (hi : h < i+1) (a : Fin 3 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (weightSymbol i) a) : False := by
    rw [show a = ![a 0,a 1,a 2] by funext j; fin_cases j <;> rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi))
      (vertex_lt A (k 0) (A.weights.typed i (a 0) (a 1) (a 2) v).1)
  have tab (n : ℕ) [NeZero n] (hi : h < n) (a : Fin (RowTyping.arity n) → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (ForRule.tableSymbol .factorial n) a) :
      False := by
    let j : Fin (width n) := ⟨0, Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos _)⟩
    have lt := vertex_lt A (k _) ((A.typing.raw (n := n) a v).vertex 0 j)
    omega
  have par (i : ℕ) (hi : h < i+2) (a : Fin 2 → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (parentSymbol i) a) : False := by
    rw [show a = ![a 0,a 1] by funext j; fin_cases j <;> rfl] at v
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi))
      (node_lt A (k 0) (A.nodes.parent_typed i (a 0) (a 1) v).1)
  have tr (n : ℕ) [NeZero n] (hi : h < n+1) (a : Fin (1 + width n + width (n+1)) → M)
      (k : ∀ j, Retained h (a j)) (v : RelMap (transferSymbol n) a) : False := by
    obtain ⟨z,l,y,rfl⟩ := exists_transferPack n a
    obtain ⟨_,nz,_⟩ := (A.maps n).typed z l y v
    have kz : Retained h z := by
      simpa only [transferPack, Fin.append_left] using
        k (Fin.castAdd (width (n+1)) (Fin.castAdd (width n) (0 : Fin 1)))
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi)) (node_lt A kz nz)
  rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
  change h < i at high
  change Unmarked i r at um
  match i,r with
  | 0,_ => exact (Nat.not_lt_zero _ high).elim
  | 1,.constant => exact ⟨1,rfl⟩
  | 1,.nodes => exact (nodes 0 high t keep rel).elim
  | 1,.vertices => exact (vertices 0 high t keep rel).elim
  | 1,.marked => exact (um rfl).elim
  | 1,.similarity => exact (sim 0 high t keep rel).elim
  | 1,.weight => exact (wt 0 high t keep rel).elim
  | 1,.table => exact (tab 1 high t keep rel).elim
  | i+2,.inl .constant => exact ⟨i+2,rfl⟩
  | i+2,.inl .nodes => exact (nodes (i+1) high t keep rel).elim
  | i+2,.inl .vertices => exact (vertices (i+1) high t keep rel).elim
  | _+2,.inl .marked => exact (um rfl).elim
  | i+2,.inl .similarity => exact (sim (i+1) high t keep rel).elim
  | i+2,.inl .weight => exact (wt (i+1) high t keep rel).elim
  | i+2,.inl .table => exact (tab (i+2) high t keep rel).elim
  | i+2,.inr .parent => exact (par i high t keep rel).elim
  | i+2,.inr .transport => exact (tr (i+1) high t keep rel).elim


/-- A retained tuple already determines its entire unmarked diagram
once the order map respects all thresholds. -/
theorem Match.all_heights (r : Match A B e h P f) (keep : ∀ x ∈ P, Retained (h+1) x)
    (l : ℕ) : (diagram l (Subtype.val : P → M)).Matches f := by
  have kf (x : P) : Retained (h+1) (f x) := by
    rw [← retained_iff (h+1) f x, ← eq_diagram rfl r.matched]
    exact (retained_iff _ _ _).mpr (keep _ x.property)
  refine ⟨r.matched.1,?_⟩
  rintro ⟨s,hs⟩ a
  change RelMap s.2 (f ∘ a) ↔ RelMap s.2 (Subtype.val ∘ a)
  have um := ((mem_unmarkedSymbols _ _).mp hs).2
  by_cases lo : s.2.val.1 ≤ h+1
  · exact r.matched.2 ⟨s,(mem_unmarkedSymbols _ _).mpr ⟨lo,um⟩⟩ a
  have hi := Nat.lt_of_not_ge lo
  by_cases con : ∃ i, s = ⟨1,thresholdSymbol i⟩
  · obtain ⟨i,rfl⟩ := con
    change RelMap (thresholdSymbol i) (f ∘ a) ↔ RelMap (thresholdSymbol i) (Subtype.val ∘ a)
    rw [show f ∘ a = ![f (a 0)] by funext j; fin_cases j; rfl,
      show Subtype.val ∘ a = ![(a 0).val] by funext j; fin_cases j; rfl]
    change Threshold i (f (a 0)) ↔ Threshold i (a 0).val
    rw [A.order.threshold_iff, B.order.threshold_iff]
    have eq := r.order_eq (a 0) (A.order.point i)
    rw [e.map_point] at eq
    exact eq.symm
  exact iff_of_false (fun v => con (low_symbol B s um hi _ (fun j => kf (a j)) v))
    (fun v => con (low_symbol A s um hi _ (fun j => keep _ (a j).property) v))

theorem Match.raise (r : Match A B e h P f) (keep : ∀ x ∈ P, Retained (h+1) x)
    (l : ℕ) (th : ∀ i ≤ l+1, ∀ t, Threshold i t → t ∈ P) :
    Match A B e l P f := by
  refine ⟨?_,r.all_heights keep _,r.orders,
    fun x i _ n => r.cuts x i (Nat.le_of_lt_succ (node_lt A (keep _ x.property) n)) n⟩
  constructor
  · intro i _ x hx y p
    exact r.closed.parent i (node_lt A (keep _ hx) (A.nodes.parent_typed _ _ _ p).1) x hx y p
  · intro n nz _ z hz a ha y tr
    obtain ⟨_,nd,_⟩ := (A.maps n).typed _ _ _ tr
    exact r.closed.transfer n (node_lt A (keep _ hz) nd) z hz a ha y tr
  · exact th
  · intro i _ x hx y hy t s
    exact r.closed.similarity i (node_lt A (keep _ hx)
      (A.nodes.similarity_typed _ _ _ _ s).1) x hx y hy t s
  · intro i _ x hx y hy t w
    exact r.closed.weight i (vertex_lt A (keep _ hx) (A.weights.typed _ _ _ _ w).1) x hx y hy t w

/-- A finite move can go to any greater height. Only the new constants
need to be matched before extending at that height. -/
theorem Match.enlarge (r : Match A B e h P f) (keep : ∀ x ∈ P, Retained (h+1) x)
    {l : ℕ} (le : h ≤ l) (fin : Q.Finite) (sub : P ⊆ Q)
    (cl : ClosedThrough (l+1) Q) (kq : ∀ x ∈ Q, Retained (l+1) x)
    (levels : ∀ i, NearLevel M i → NearLevel N i)
    (fixed : A.order.Cofinal → ∀ i, NearLevel M i → ∃ x : P, Near i x.val) :
    ∃ g : Q → N, Match A B e l Q g ∧ ∀ x : P, g ⟨x.val,sub x.property⟩ = f x := by
  let R := {x | x ∈ Q ∧ (x ∈ P ∨ InOrder x)}
  have cr : ClosedThrough (h+1) R :=
    ManyPoints.closed_orders (A.finiteLaws_through _) r.closed (cl.truncate (Nat.succ_le_succ le))
  have kr : ∀ x ∈ R, Retained (h+1) x :=
    fun x hx => hx.2.elim (keep x) Or.inl
  have sr : P ⊆ R := fun _ hx => ⟨sub hx,.inl hx⟩
  have rq : R ⊆ Q := fun _ hx => hx.1
  obtain ⟨g,m,old,ord,_⟩ := B.extend_many_in_models A (Nat.succ_pos h)
    (fin.subset rq) sr r.closed cr kr r.matched (e.orderMatchThrough _) r.orders
  have mr : Match A B e h R g := by
    refine ⟨cr,m,ord,?_⟩
    intro x i hi n
    have xp := x.property.2.resolve_right (A.order.disjoint (.nodes i) .order (by simp) _ n)
    have eq : g x = f ⟨x.val,xp⟩ := old ⟨x.val,xp⟩
    rw [eq]
    exact r.cuts ⟨x.val,xp⟩ i hi n
  have raised := mr.raise kr l (fun i hi t ht => ⟨cl.threshold i hi t ht,.inr (by
    rw [(A.order.threshold_iff i t).mp ht]
    exact A.order.value_mem _)⟩)
  have anchor (co : A.order.Cofinal) (i) (_ : i ≤ l) (near : NearLevel M i) :
      ∃ x : R, Near i x.val := by
    obtain ⟨x,hx⟩ := fixed co i near
    exact ⟨⟨_,sr x.property⟩,hx⟩
  obtain ⟨k,mk,ag⟩ := raised.extend fin rq cl kq levels anchor
  exact ⟨k,mk,fun x => (ag ⟨_,sr x.property⟩).trans (old x)⟩


/-- A stage of the back-and-forth. The height may increase at every move.
For cofinal thresholds retain the whole finite near path from the outset. -/
structure Stage (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order) where
  height : ℕ
  dom : Set M
  map : dom → N
  fin : dom.Finite
  keep : ∀ x ∈ dom, Retained (height+1) x
  good : Match A B e height dom map
  fixed : A.order.Cofinal → ∀ i, NearLevel M i → ∃ x : dom, Near i x.val

namespace Stage

def Rel (p : Stage A B e) (x : M) (y : N) : Prop :=
  ∃ hx : x ∈ p.dom, p.map ⟨x,hx⟩ = y

instance : Preorder (Stage A B e) where
  le p q := ∀ ⦃x y⦄, p.Rel x y → q.Rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ a b _ _ h := b (a h)

variable (p : Stage A B e)

theorem pair {x z : M} {y t : N} (a : p.Rel x y) (b : p.Rel z t) :
    x = z ↔ y = t := by
  obtain ⟨hx,rfl⟩ := a
  obtain ⟨hz,rfl⟩ := b
  exact ⟨fun h => congrArg p.map (Subtype.ext h),
    fun h => congrArg Subtype.val (p.good.matched.1 h)⟩

theorem reverse (levels : ∀ i, NearLevel N i → NearLevel M i) :
    ∃ q : Stage B A e.symm, ∀ x y, q.Rel y x ↔ p.Rel x y := by
  let _ : Finite p.dom := p.fin.to_subtype
  have same := eq_diagram rfl p.good.matched
  have m : (diagram (p.height+1) p.map).Matches (Subtype.val : p.dom → M) := by
    rw [← same]
    exact diagram_matches _ _ Subtype.val_injective
  obtain ⟨g,mg,old⟩ := reindex_match p.good.matched.1 m
    (g := (Subtype.val : Set.range p.map → N)) Subtype.val_injective
    (by rw [Subtype.range_val])
  have keep : ∀ y ∈ Set.range p.map, Retained (p.height+1) y := by
    rintro _ ⟨x,rfl⟩
    rw [← retained_iff _ p.map x, ← same]
    exact (retained_iff _ _ _).mpr (p.keep _ x.property)
  have good : Match B A e.symm p.height (Set.range p.map) g := by
    refine ⟨closed_range_of_match (A.finiteLaws_through _) B p.good.closed p.good.matched,
      mg,?_,?_⟩
    · rintro ⟨_,x,rfl⟩ hy
      let y : OrderPoint N := ⟨p.map x,hy⟩
      refine (old _ x rfl).trans ((p.good.order_eq x (e.toEquiv.symm y)).mpr ?_)
      rw [Equiv.apply_symm_apply]
    · rintro ⟨_,x,rfl⟩ i hi n
      have v := (Restriction.node_iff _ p.map i x).mpr ⟨Nat.lt_succ_of_le hi,n⟩
      rw [← same] at v
      have nx := ((Restriction.node_iff _ _ _ _).mp v).2
      rw [old _ x rfl]
      rcases p.good.cuts x i hi nx with ⟨a,b⟩ | ⟨d,a,b⟩
      · exact .inl ⟨b,a⟩
      · refine .inr ⟨e.toEquiv d,b,?_⟩
        change HasCutValue A.order i x.val (e.toEquiv.symm (e.toEquiv d)).val
        rwa [Equiv.symm_apply_apply]
  have fixed (co : B.order.Cofinal) (i) (near : NearLevel N i) :
      ∃ y : Set.range p.map, Near i y.val := by
    obtain ⟨x,nx⟩ := p.fixed (e.cofinal_iff.mpr co) i (levels i near)
    have hi := Nat.le_of_lt_succ (node_lt A (p.keep _ x.property) nx.node)
    exact ⟨⟨_,Set.mem_range_self x⟩,((p.good.cuts x i hi nx.node).near_iff A B).mp nx⟩
  refine ⟨⟨_,_,g,Set.finite_range _,keep,good,fixed⟩,fun x y => ?_⟩
  constructor
  · intro rel
    obtain ⟨hy,eq⟩ := rel
    obtain ⟨a,rfl⟩ := hy
    have h : a.val = x := (old ⟨_,Set.mem_range_self a⟩ a rfl).symm.trans eq
    rw [← h]
    exact ⟨a.property,rfl⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨show p.map ⟨x,hx⟩ ∈ Set.range p.map from ⟨⟨x,hx⟩,rfl⟩,old _ ⟨x,hx⟩ rfl⟩

private theorem mono {l : ℕ} (le : h ≤ l) (k : Retained h x) : Retained l x := by
  rcases k with o | ⟨i,hi,v⟩ | ⟨i,hi,v⟩
  · exact .inl o
  · exact .inr (.inl ⟨i,lt_of_lt_of_le hi le,v⟩)
  · exact .inr (.inr ⟨i,lt_of_lt_of_le hi le,v⟩)

open FiniteClosure in
theorem forth (levels : ∀ i, NearLevel M i → NearLevel N i) (fin : S.Finite)
    (typed : ∀ x ∈ S, Retained h x) :
    ∃ q : Stage A B e, p ≤ q ∧ S ⊆ q.dom := by
  let l := max p.height h
  let D := carrier (l+1) (p.dom ∪ S)
  have sub := subset_carrier (l+1) (p.dom ∪ S)
  have pd : p.dom ⊆ D := Set.subset_union_left.trans sub
  have seed : ∀ x ∈ p.dom ∪ S, Retained (l+1) x := by
    rintro x (hx | hx)
    · exact mono (Nat.succ_le_succ (le_max_left _ _)) (p.keep _ hx)
    · exact mono ((le_max_right _ _).trans (Nat.le_succ _)) (typed _ hx)
  have kd := carrier_retained A.toLocalLaws seed
  have fd := carrier_finite A.toLocalLaws (l+1) (p.fin.union fin)
  obtain ⟨g,mg,old⟩ := p.good.enlarge p.keep (le_max_left _ _) fd pd
    (carrier_closed A.toLocalLaws _ _) kd levels p.fixed
  have fix (co : A.order.Cofinal) (i) (near : NearLevel M i) : ∃ x : D, Near i x.val := by
    obtain ⟨x,n⟩ := p.fixed co i near
    exact ⟨⟨_,pd x.property⟩,n⟩
  refine ⟨⟨l,D,g,fd,kd,mg,fix⟩,?_,Set.subset_union_right.trans sub⟩
  rintro x _ ⟨hx,rfl⟩
  exact ⟨pd hx,old ⟨x,hx⟩⟩

theorem back (levels : ∀ i, NearLevel M i ↔ NearLevel N i) (fin : T.Finite)
    (typed : ∀ y ∈ T, Retained h y) :
    ∃ q : Stage A B e, p ≤ q ∧ ∀ y ∈ T, ∃ x, q.Rel x y := by
  obtain ⟨r,hr⟩ := p.reverse (fun i => (levels i).mpr)
  obtain ⟨s,le,sub⟩ := r.forth (fun i => (levels i).mpr) fin typed
  obtain ⟨q,hq⟩ := s.reverse (fun i => (levels i).mp)
  exact ⟨q,fun x y a => (hq y x).mpr (le ((hr x y).mpr a)),
    fun y hy => ⟨_,(hq y _).mpr ⟨sub hy,rfl⟩⟩⟩

end Stage



/-- When thresholds are bounded the two lowest thresholds alone form
a starting stage. No near nodes have to be chosen in advance. -/
theorem Stage.bounded (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (bad : ¬ A.order.Cofinal) : Nonempty (Stage A B e) := by
  let P := Set.range (fun j : Fin 2 => A.order.value j.val)
  have mem : ∀ x ∈ P, InOrder x := by
    rintro _ ⟨j,rfl⟩
    exact A.order.value_mem _
  let a : P → OrderPoint M := fun x => ⟨x.val,mem _ x.property⟩
  let f : P → N := fun x => (e.toEquiv (a x)).val
  have no (x) (hx : x ∈ P) (i) : ¬ Node i x :=
    A.order.disjoint .order (.nodes i) (by simp) _ (mem _ hx)
  have cl : ClosedThrough 1 P := by
    constructor
    · intro i hi; omega
    · intro i nz hi; have := NeZero.pos i; omega
    · intro i hi t ht
      exact ⟨⟨i,Nat.lt_succ_of_le hi⟩, ((A.order.threshold_iff i t).mp ht).symm⟩
    · intro i _ x hx y _ t s
      exact (no _ hx _ (A.nodes.similarity_typed _ _ _ _ s).1).elim
    · intro i _ x hx y _ t w
      exact (A.order.disjoint .order (.vertices i) (by simp) _ (mem x hx)
        (A.weights.typed _ _ _ _ w).1).elim
  refine ⟨⟨0,P,f,Set.finite_range _,fun _ hx => .inl (mem _ hx),
    ⟨cl,⟨?_,?_⟩,fun _ _ => rfl,fun x i _ n => (no _ x.property i n).elim⟩,
    fun co => (bad co).elim⟩⟩
  · intro x y eq
    exact Subtype.ext (congrArg (Subtype.val : OrderPoint M → M)
      (show a x = a y from e.toEquiv.injective (Subtype.ext eq)))
  rintro ⟨s,hs⟩ t
  change RelMap s.2 (f ∘ t) ↔ RelMap s.2 (Subtype.val ∘ t)
  have th (i : ℕ) (v : Fin 1 → P) :
      RelMap (thresholdSymbol i) (f ∘ v) ↔ RelMap (thresholdSymbol i) (Subtype.val ∘ v) := by
    rw [show f ∘ v = ![f (v 0)] by funext j; fin_cases j; rfl,
      show Subtype.val ∘ v = ![(v 0).val] by funext j; fin_cases j; rfl]
    exact e.threshold_iff i (a (v 0))
  by_cases high : 0 < s.2.val.1
  · have um := ((mem_unmarkedSymbols _ _).mp hs).2
    by_cases con : ∃ i, s = ⟨1,thresholdSymbol i⟩
    · obtain ⟨i,rfl⟩ := con
      exact th i t
    exact iff_of_false
      (fun v => con (low_symbol B s um high (f ∘ t)
        (fun j => .inl (e.toEquiv (a (t j))).property) v))
      (fun v => con (low_symbol A s um high (Subtype.val ∘ t)
        (fun j => .inl (a (t j)).property) v))
  rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
  change ¬ 0 < i at high
  have eq : i = 0 := by omega
  subst i
  match r with
  | .initial => exact th 0 t
  | .order =>
    change Fin 1 → P at t
    change RelMap SortTag.order.symbol (f ∘ t) ↔ RelMap SortTag.order.symbol (Subtype.val ∘ t)
    rw [show f ∘ t = ![f (t 0)] by funext j; fin_cases j; rfl,
      show Subtype.val ∘ t = ![(t 0).val] by funext j; fin_cases j; rfl]
    exact iff_of_true (e.toEquiv (a (t 0))).property (a (t 0)).property
  | .lt =>
    change Fin 2 → P at t
    change RelMap ltSymbol (f ∘ t) ↔ RelMap ltSymbol (Subtype.val ∘ t)
    rw [show f ∘ t = ![f (t 0),f (t 1)] by funext j; fin_cases j <;> rfl,
      show Subtype.val ∘ t = ![(t 0).val,(t 1).val] by funext j; fin_cases j <;> rfl]
    exact e.below_iff (a (t 0)) (a (t 1))

end Exceptional

end VCSimpler.FO.Auxiliary
