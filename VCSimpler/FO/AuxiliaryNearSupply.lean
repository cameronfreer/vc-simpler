module

public import VCSimpler.FO.AuxiliaryHighNode
public import VCSimpler.FO.AuxiliaryCuts
public import VCSimpler.FO.AuxiliaryManyPoints
import Mathlib.Basic.Countable.Basic
import Mathlib.Order.Ideal

/-! # High similarities from S5 and matching near nodes

Close the old list under parents and add all required order points.
This leaves the top level unchanged, so the prescribed similarities
specify the whole one-point extension.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {M N ι : Type} [lang.Structure M] [lang.Structure N]

namespace HighNode

open FiniteClosure

private theorem level (l : Laws M) {x : M} {i j : ℕ} (a : Node i x) (b : Node j x) :
    i = j := by
  by_contra ne
  exact l.order.disjoint (.nodes i) (.nodes j) (by simpa using ne) x a b

/-- At the first level use any old node for the unused parent parameter. -/
private theorem root [Finite ι] [Nonempty ι] (l : Laws M) (n : ℕ) (p : M)
    (hp : ∀ j, n = j+1 → Node j p) (v : ι → M) (d : ι → OrderPoint M)
    (nv : ∀ a, Node n (v a)) :
    ∃ (D : Set M) (q : D), D.Finite ∧ ClosedThrough (n+1) D ∧
      (∀ x ∈ D, Retained (n+1) x) ∧ (∀ x ∈ D, ∀ i, ¬ Vertex i x) ∧
      (∀ j, n = j+1 → q.val = p) ∧ (∀ a, v a ∈ D) ∧ (∀ a, (d a).val ∈ D) ∧
      ∀ x ∈ D, Node n x → ∃ a, v a = x := by
  have par : ∃ q : M, (∃ i < n+1, Node i q) ∧ (∀ j, n = j+1 → q = p) ∧
      (Node n q → ∃ a, v a = q) := by
    cases n with
    | zero =>
      obtain ⟨a⟩ := ‹Nonempty ι›
      exact ⟨v a, ⟨0, by omega, nv a⟩, fun j h => by omega, fun _ => ⟨a,rfl⟩⟩
    | succ n =>
      exact ⟨p, ⟨n, by omega, hp n rfl⟩, fun _ _ => rfl,
        fun h => (Nat.succ_ne_self n (level l h (hp n rfl))).elim⟩
  obtain ⟨q, ⟨j, hj, nq⟩, qp, top⟩ := par
  let S := insert q (Set.range v)
  let X := nodes (n+1) S
  let O := orderValues (n+1) X ∅ ∪ Set.range (fun a => (d a).val)
  let D := X ∪ O
  have fo : X.Finite := nodes_finite l.nodes _ ((Set.finite_range v).insert q)
  have val : ∀ x ∈ O, InOrder x := by
    rintro x (hx | ⟨a,rfl⟩)
    · exact orderValues_typed l.toLocalLaws hx
    · exact (d a).property
  have only {i x} (hx : x ∈ D) (nx : Node i x) : x ∈ X :=
    hx.resolve_right (fun o => l.order.disjoint (.nodes i) .order (by simp) x nx (val x o))
  have no : ∀ x ∈ D, ∀ i, ¬ Vertex i x := by
    rintro x (hx | hx) i
    · obtain ⟨k, _, nk⟩ := nodes_typed hx
      exact l.order.disjoint (.nodes k) (.vertices i) (by simp) x nk
    · exact l.order.disjoint .order (.vertices i) (by simp) x (val x hx)
  have cl : ClosedThrough (n+1) D := by
    constructor
    · intro i _ x hx y py
      exact .inl (nodes_parent l.toLocalLaws
        (only hx (l.nodes.parent_typed _ _ _ py).1) py)
    · intro i _ _ z _ a sub y tr
      obtain ⟨_,_,_,input,_⟩ := (l.maps i).typed _ _ _ tr
      let k : Fin (width i) := ⟨0, Nat.mul_pos (NeZero.pos i) (Nat.factorial_pos _)⟩
      exact (no _ (sub (Set.mem_range_self k)) _ (input.2.1 k)).elim
    · exact fun i hi t ht => .inr (.inl (.inl ⟨i,hi,ht⟩))
    · intro i hi x hx y hy t s
      obtain ⟨a,b,_⟩ := l.nodes.similarity_typed _ _ _ _ s
      exact .inr (.inl (.inr (.inl ⟨i, hi, x, only hx a, y, only hy b, s⟩)))
    · intro i _ x hx y _ u w
      exact (no x hx i (l.weights.typed _ _ _ _ w).1).elim
  have fq : q ∈ D := .inl (node_mem (.inl rfl : q ∈ S) hj nq)
  refine ⟨D, ⟨q, fq⟩, fo.union ((orderValues_finite l.toLocalLaws _ fo Set.finite_empty).union
    (Set.finite_range _)), cl, ?_, no, qp, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact .inr (.inl (nodes_typed hx))
    · exact .inl (val x hx)
  · exact fun a => .inl (node_mem (show v a ∈ S from .inr (Set.mem_range_self a))
      (Nat.lt_succ_self n) (nv a))
  · exact fun a => .inr (.inr (Set.mem_range_self a))
  · intro x hx nx
    obtain ⟨m,hm,y,hy,ny,i,anc⟩ := only hx nx
    obtain rfl := level l nx anc.node
    have := anc.le
    obtain rfl : m = n := by omega
    rw [anc.eq]
    rcases hy with rfl | h
    · exact top ny
    · exact h

end HighNode

/-- Any admissible finite list of similarities at or above the floor is
realized by S5, with the prescribed parent whenever the level has one. -/
theorem Laws.supply_node (l : Laws M) (n : ℕ) (p : M) (hp : ∀ j, n = j+1 → Node j p)
    [Finite ι] [Nonempty ι] (v : ι → M) (d : ι → OrderPoint M)
    (nv : ∀ a, Node n (v a)) (inj : Function.Injective v)
    (floor : ∀ a, ¬ Below (d a).val (l.order.value 0))
    (bound : ∀ a j, n = j+1 → ∀ q t, Parent j (v a) q → Similarity j p q t →
      ¬ Below t (d a).val)
    (triple : ∀ a b t, Similarity n (v a) (v b) t →
      SimilarityTriple (d a).val (d b).val t) :
    ∃ w, Node n w ∧ ParentAt n w p ∧ ∀ a, Similarity n w (v a) (d a).val := by
  obtain ⟨D,q,fin,cl,ret,no,qp,mv,md,top⟩ := HighNode.root l n p hp v d nv
  let f : D → M := Subtype.val
  let _ := (Restriction.diagram (n+1) f).model
  let _ : Finite D := fin.to_subtype
  let vs (a) : D := ⟨v a, mv a⟩
  let ds (a) : D := ⟨(d a).val, md a⟩
  let r : HighNode.Request D ι := {
    n := n
    src := Restriction.of_closed l cl
    retained := fun x => (Restriction.retained_iff _ f x).mpr (ret _ x.property)
    noVertex := fun i x h => no _ x.property i ((Restriction.vertex_iff _ f i x).mp h).2
    p := q
    parent := by
      intro j hj
      apply (Restriction.node_iff _ f _ _).mpr
      refine ⟨by omega, ?_⟩
      change Node j q.val
      rw [qp j hj]
      exact hp j hj
    v := vs
    inj := fun _ _ eq => inj (congrArg f eq)
    node := fun a => (Restriction.node_iff _ f _ _).mpr ⟨Nat.lt_succ_self _, nv a⟩
    top := by
      intro x hx
      obtain ⟨a,h⟩ := top _ x.property ((Restriction.node_iff _ f n x).mp hx).2
      exact ⟨a,Subtype.ext h⟩
    d := ds
    ord := fun a => (Restriction.inOrder_iff _ f _).mpr (d a).property
    floor := by
      intro a t ht lt
      have eq := (l.order.threshold_iff 0 _).mp ((Restriction.threshold_iff _ f 0 t).mp ht).2
      exact floor a (eq ▸ (Restriction.below_iff _ f _ _).mp lt)
    bound := by
      intro a j hj y t py s lt
      have par := ((Restriction.parent_iff _ f _ _ _).mp py).2
      have sim := ((Restriction.similarity_iff _ f _ _ _ _).mp s).2
      have e : f q = p := qp j hj
      rw [e] at sim
      exact bound a j hj _ _ par sim ((Restriction.below_iff _ f _ _).mp lt)
    triple := by
      intro a b t s
      simp only [SimilarityTriple, Restriction.below_iff (n+1) f]
      exact triple a b _ ((Restriction.similarity_iff _ f _ _ _ _).mp s).2 }
  have matchRoot : (Restriction.diagram (n+1) (id : D → D)).Matches f := by
    refine ⟨Subtype.val_injective, fun s a => ?_⟩
    exact ((Restriction.rel_iff (n+1) f s.val.2 a).trans (and_iff_right s.property)).symm
  obtain ⟨w,nw,pw,sw⟩ := r.realize l f matchRoot
  refine ⟨w,nw,?_,sw⟩
  intro j hj
  rw [← qp j hj]
  exact pw j hj

/-- The unmarked high requests used in the exceptional-model argument
are consequences of the actual extension axioms. -/
theorem Laws.highNodeSupply (l : Laws M) : HighNodeSupply l.order := by
  intro n p hp ι _ _ v d nv inj high bound triple
  exact l.supply_node n p hp v d nv inj (fun a lt =>
    l.order.irrefl _ (l.order.trans _ _ _ (high a 0) lt)) bound triple

theorem highNodeSupply_of_model (h : M ⊨ theory) :
    HighNodeSupply ((model_iff M).mp h).order :=
  ((model_iff M).mp h).highNodeSupply

/-- All near nodes, retaining their original elements of the model. -/
def nearSet (M : Type) [lang.Structure M] : Set M := {x | ∃ i, Near i x}

namespace NearMatch

variable {A : Laws M} {B : Laws N} {e : ThresholdIso A.order B.order}
  {S : Set M} {f : M → N}

private theorem enlarge (m : NearMatch A B e S f) (fin : S.Finite)
    {x : M} (hx : x ∈ nearSet M) :
    ∃ T : Set M, T.Finite ∧ (∀ a ∈ T, ∃ j, Near j a) ∧
      (∀ {a j q}, a ∈ T → Parent j a q → q ∈ T) ∧ S ⊆ T ∧ x ∈ T := by
  obtain ⟨i, nx⟩ := hx
  let X := FiniteClosure.nodes (i+1) {x}
  have fx : X.Finite := FiniteClosure.nodes_finite A.nodes _ (Set.finite_singleton _)
  refine ⟨S ∪ X, fin.union fx, ?_, ?_, Set.subset_union_left,
    .inr (FiniteClosure.node_mem (Set.mem_singleton _) (Nat.lt_succ_self i) nx.node)⟩
  · rintro a (ha | ⟨k,_,b,hb,nb,j,anc⟩)
    · exact m.typed a ha
    · obtain rfl : b = x := hb
      obtain rfl := HighNode.level A nx.node nb
      exact ⟨j,nx.ancestor A.marks anc⟩
  · rintro a j q (ha | ha) p
    · exact .inl (m.closed ha p)
    · exact .inr (FiniteClosure.nodes_parent A.toLocalLaws ha p)

/-- A forward move in actual models, adding all missing ancestors along
with the requested near node. -/
theorem forth (m : NearMatch A B e S f) (fin : S.Finite)
    (levels : ∀ i, NearLevel M i → NearLevel N i) {x : M} (hx : x ∈ nearSet M) :
    ∃ T g, T.Finite ∧ NearMatch A B e T g ∧ S ⊆ T ∧ Set.EqOn g f S ∧ x ∈ T := by
  obtain ⟨T, ft, typed, closed, sub, mem⟩ := m.enlarge fin hx
  obtain ⟨g, mg, old⟩ := m.extendFinite B.highNodeSupply levels ft typed closed sub
  exact ⟨T, g, ft, mg, sub, old, mem⟩

/-- A reverse move, still written in the original direction. -/
theorem back_one (m : NearMatch A B e S f) (fin : S.Finite)
    (levels : ∀ i, NearLevel N i → NearLevel M i) {y : N} (hy : y ∈ nearSet N) :
    ∃ T g, T.Finite ∧ NearMatch A B e T g ∧ S ⊆ T ∧ Set.EqOn g f S ∧ y ∈ g '' T := by
  obtain ⟨_, inv, _⟩ := m.inverse
  obtain ⟨U, fu, typed, closed, sub, mem⟩ := inv.enlarge (fin.image f) hy
  obtain ⟨T, g, ft, mg, st, old, eq⟩ := m.back A.highNodeSupply levels fu typed closed sub
  exact ⟨T, g, ft, mg, st, old, eq.symm ▸ mem⟩

private structure Stage (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order) where
  dom : Set M
  map : M → N
  fin : dom.Finite
  good : NearMatch A B e dom map

private instance : Preorder (Stage A B e) where
  le a b := a.dom ⊆ b.dom ∧ Set.EqOn b.map a.map a.dom
  le_refl _ := ⟨Set.Subset.rfl, Set.eqOn_refl _ _⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, fun _ hx => (k.2 (h.1 hx)).trans (h.2 hx)⟩

/-- A finite match extends to the entire near part of two countable
models. In particular the order isomorphism is fixed throughout. -/
theorem extendCountable [Countable (nearSet M)] [Countable (nearSet N)]
    (m : NearMatch A B e S f) (fin : S.Finite)
    (levels : ∀ i, NearLevel M i ↔ NearLevel N i) :
    ∃ g, NearMatch A B e (nearSet M) g ∧ Set.EqOn g f S ∧
      Set.BijOn g (nearSet M) (nearSet N) := by
  let start : Stage A B e := ⟨S,f,fin,m⟩
  let _ := Encodable.ofCountable (↥(nearSet M) ⊕ ↥(nearSet N))
  let D : ↥(nearSet M) ⊕ ↥(nearSet N) → Order.Cofinal (Stage A B e)
    | .inl x => ⟨{a | x.val ∈ a.dom}, fun a => by
        obtain ⟨T,g,ft,mg,sub,old,hx⟩ :=
          a.good.forth a.fin (fun i => (levels i).mp) x.property
        exact ⟨⟨T,g,ft,mg⟩, hx, sub, old⟩⟩
    | .inr y => ⟨{a | y.val ∈ a.map '' a.dom}, fun a => by
        obtain ⟨T,g,ft,mg,sub,old,hy⟩ :=
          a.good.back_one a.fin (fun i => (levels i).mpr) y.property
        exact ⟨⟨T,g,ft,mg⟩, hy, sub, old⟩⟩
  let c := Order.sequenceOfCofinals start D
  have mono : Monotone c := Order.sequenceOfCofinals.monotone _ _
  have total {x} (hx : x ∈ nearSet M) : ∃ n, x ∈ (c n).dom :=
    ⟨_, Order.sequenceOfCofinals.encode_mem start D (.inl ⟨x,hx⟩)⟩
  have stable (x : M) : ∃ y, ∀ n, x ∈ (c n).dom → y = (c n).map x := by
    by_cases h : ∃ k, x ∈ (c k).dom
    · obtain ⟨k,hk⟩ := h
      refine ⟨(c k).map x, fun n hn => ?_⟩
      exact ((mono (le_max_left k n)).2 hk).symm.trans ((mono (le_max_right k n)).2 hn)
    · exact ⟨B.order.value 0, fun n hn => (h ⟨n,hn⟩).elim⟩
  choose g fixed using stable
  have good : NearMatch A B e (nearSet M) g := by
    refine ⟨fun _ h => h, ?_, ?_, ?_, ?_⟩
    · intro x i hx nx
      obtain ⟨n,hn⟩ := total hx
      rw [fixed x n hn]
      exact (c n).good.near hn nx
    · intro x j p hx par
      obtain ⟨n,hn⟩ := total hx
      exact (c n).good.typed p ((c n).good.closed hn par)
    · intro x j p hx par
      obtain ⟨n,hn⟩ := total hx
      rw [fixed x n hn, fixed p n ((c n).good.closed hn par)]
      exact (c n).good.parent hn par
    · intro x y i hx hy d s
      obtain ⟨n,hn⟩ := total hx
      obtain ⟨k,hk⟩ := total hy
      have u := (mono (le_max_left n k)).1 hn
      have v := (mono (le_max_right n k)).1 hk
      rw [fixed x _ u, fixed y _ v]
      exact (c _).good.sim u v d s
  refine ⟨g, good, fun x hx => fixed x 0 hx, ?_, good.injOn, ?_⟩
  · rintro x ⟨i, nx⟩
    exact ⟨i, good.near ⟨i, nx⟩ nx.node⟩
  · intro y hy
    have hit : ∃ n, y ∈ (c n).map '' (c n).dom :=
      ⟨_, Order.sequenceOfCofinals.encode_mem start D (.inr ⟨y,hy⟩)⟩
    obtain ⟨n,x,hx,eq⟩ := hit
    exact ⟨x, (c n).good.typed _ hx, (fixed x n hx).trans eq⟩

end NearMatch

/-- The induced isomorphism on all near nodes, over the chosen order map. -/
structure NearIso {o : OrderLaws M} {p : OrderLaws N} (e : ThresholdIso o p) where
  toEquiv : ↥(nearSet M) ≃ ↥(nearSet N)
  near_iff : ∀ i x, Near i (toEquiv x).val ↔ Near i x.val
  parent_iff : ∀ i x y, Parent i (toEquiv x).val (toEquiv y).val ↔ Parent i x.val y.val
  similarity_iff : ∀ i x y d,
    Similarity i (toEquiv x).val (toEquiv y).val (e.toEquiv d).val ↔
      Similarity i x.val y.val d.val

/-- Homogeneity of the near part over a fixed threshold isomorphism. -/
theorem NearMatch.extendIso [Countable (nearSet M)] [Countable (nearSet N)]
    {A : Laws M} {B : Laws N} {e : ThresholdIso A.order B.order}
    {S : Set M} {f : M → N} (m : NearMatch A B e S f) (fin : S.Finite)
    (levels : ∀ i, NearLevel M i ↔ NearLevel N i) :
    ∃ E : NearIso e, ∀ x : nearSet M, x.val ∈ S → (E.toEquiv x).val = f x.val := by
  obtain ⟨g,mg,old,bij⟩ := m.extendCountable fin levels
  obtain ⟨r,mr,left⟩ := mg.inverse
  have mem (x : nearSet M) : g x.val ∈ g '' nearSet M := Set.mem_image_of_mem _ x.property
  refine ⟨⟨bij.equiv g, ?_, ?_, ?_⟩, fun _ hx => old hx⟩
  · intro i x
    change Near i (g x.val) ↔ _
    refine ⟨fun h => ?_, fun h => mg.near x.property h.node⟩
    have a := mr.near (mem x) h.node
    rwa [left x.property] at a
  · intro i x y
    change Parent i (g x.val) (g y.val) ↔ _
    refine ⟨fun h => ?_, fun h => mg.parent x.property h⟩
    have a := mr.parent (mem x) h
    rwa [left x.property, left y.property] at a
  · intro i x y d
    change Similarity i (g x.val) (g y.val) (e.toEquiv d).val ↔ _
    refine ⟨fun h => ?_, mg.sim x.property y.property d⟩
    have a := mr.sim (mem x) (mem y) (e.toEquiv d) h
    have eq : e.symm.toEquiv (e.toEquiv d) = d := e.toEquiv.symm_apply_apply d
    rwa [left x.property, left y.property, eq] at a

/-- The order and near-level code determines the order together with
the entire near part, including all parent and similarity relations. -/
theorem model_nearIso [Countable M] [Countable N] (hm : M ⊨ theory) (hn : N ⊨ theory) :
    let A := (model_iff M).mp hm
    let B := (model_iff N).mp hn
    orderPathCode A.order A.nodes A.marks = orderPathCode B.order B.nodes B.marks →
      ∃ e : ThresholdIso A.order B.order, Nonempty (NearIso e) := by
  intro A B code
  obtain ⟨⟨e⟩,levels⟩ := (orderPathCode_eq_iff A.order A.nodes A.marks
    B.order B.nodes B.marks).mp code
  have empty : NearMatch A B e ∅ (fun _ => B.order.value 0) := by
    constructor <;> intros <;> contradiction
  obtain ⟨E, _⟩ := empty.extendIso Set.finite_empty levels
  exact ⟨e, ⟨E⟩⟩

/-- Agreement of the value r on corresponding nodes, including infinity. -/
def CutAgreement {o : OrderLaws M} {p : OrderLaws N} (e : ThresholdIso o p)
    (i : ℕ) (x : M) (y : N) : Prop :=
  (Near i x ∧ Near i y) ∨ ∃ d : OrderPoint M,
    HasCutValue o i x d.val ∧ HasCutValue p i y (e.toEquiv d).val

namespace CutAgreement

variable (A : Laws M) (B : Laws N) {e : ThresholdIso A.order B.order}
  {i : ℕ} {x : M} {y : N}

private theorem lt (e : ThresholdIso A.order B.order) (d : OrderPoint M) (m : ℕ) :
    Below (e.toEquiv d).val (B.order.value m) ↔ Below d.val (A.order.value m) := by
  have h := e.below_iff d (A.order.point m)
  rw [e.map_point] at h
  exact h

theorem near_iff (h : CutAgreement e i x y) : Near i x ↔ Near i y := by
  rcases h with ⟨a,b⟩ | ⟨_,a,b⟩
  · exact iff_of_true a b
  · exact iff_of_false (a.not_near A.nodes A.marks) (b.not_near B.nodes B.marks)

theorem value_iff (h : CutAgreement e i x y) (d : OrderPoint M) :
    HasCutValue A.order i x d.val ↔ HasCutValue B.order i y (e.toEquiv d).val := by
  rcases h with ⟨a,b⟩ | ⟨t,a,b⟩
  · exact iff_of_false (fun v => v.not_near A.nodes A.marks a)
      (fun v => v.not_near B.nodes B.marks b)
  constructor
  · intro v
    have eq : d = t := Subtype.ext (v.unique a A.nodes A.marks)
    exact eq.symm ▸ b
  · intro v
    have eq : d = t := e.toEquiv.injective (Subtype.ext (v.unique b B.nodes B.marks))
    exact eq.symm ▸ a

theorem projected_iff (h : CutAgreement e i x y) (j : ℕ) :
    Projected i j x ↔ Projected i j y := by
  by_cases ij : i ≤ j
  · rcases h with ⟨a,b⟩ | ⟨d,a,b⟩
    · exact iff_of_true (a j ij) (b j ij)
    rw [a.projected_iff A.nodes A.marks A.childSupply ij,
      b.projected_iff B.nodes B.marks B.childSupply ij, lt A B e d]
  exact iff_of_false (fun a => ij a.le) (fun b => ij b.le)

theorem marked_iff (h : CutAgreement e i x y) : Marked i x ↔ Marked i y := by
  rcases h with ⟨a,b⟩ | ⟨d,a,b⟩
  · exact iff_of_true (a.marked A.marks) (b.marked B.marks)
  rw [a.marked_iff A.nodes A.marks A.childSupply, b.marked_iff B.nodes B.marks B.childSupply,
    lt A B e d]

end CutAgreement

/-- On a matched closed diagram, the similarity to a matched projected
center recovers finite values. On a near level a near center also
detects the infinite value, using the full projected balls. -/
theorem cutAgreement_of_center {h i m : ℕ} {Q : Set M} {g : Q → N}
    (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (closed : ClosedThrough h Q)
    (mg : (Restriction.diagram h (Subtype.val : Q → M)).Matches g)
    (orders : ∀ a : Q, ∀ ha : InOrder a.val, g a = (e.toEquiv ⟨a.val,ha⟩).val)
    (hi : i < h) (x z : Q) (nx : Node i x.val)
    (a : Projected i m z.val) (b : Projected i m (g z))
    (anchor : Near i x.val → ∃ u : Q, Near i u.val ∧ Near i (g u))
    (high : ∀ d, HasCutValue A.order i x.val d → Below d (A.order.value (m+1))) :
    CutAgreement e i x.val (g x) := by
  have transport (z : Q) (d : OrderPoint M) (s : Similarity i x.val z.val d.val) :
      Similarity i (g x) (g z) (e.toEquiv d).val := by
    let t : Q := ⟨d.val, closed.similarity i hi _ x.property _ z.property _ s⟩
    have u := (Restriction.similarity_iff h (Subtype.val : Q → M) i x z t).mpr ⟨hi, s⟩
    rw [Restriction.eq_diagram rfl mg] at u
    have v := ((Restriction.similarity_iff h g i x z t).mp u).2
    rw [orders t d.property] at v
    exact v
  by_cases near : Near i x.val
  · refine .inl ⟨near, ?_⟩
    obtain ⟨z,na,nb⟩ := anchor near
    by_cases eq : x.val = z.val
    · rw [show x = z from Subtype.ext eq]
      exact nb
    obtain ⟨t,s⟩ := (A.nodes.similarity _ _ _ nx na.node eq).exists
    let d : OrderPoint M := ⟨t,(A.nodes.similarity_typed _ _ _ _ s).2.2.2⟩
    have v := transport z d s
    refine (nb.ball_iff B.order B.nodes B.marks B.childSupply _).mpr
      ⟨(B.nodes.similarity_typed _ _ _ _ v).1,
        .inr ⟨_, B.nodes.symm _ _ _ _ v, fun k => ?_⟩⟩
    have u := (e.below_iff (A.order.point k) d).mpr
      (near.similarity_upper na A.order A.nodes A.marks s k)
    rw [e.map_point] at u
    exact u
  · obtain ⟨t, ht, _⟩ := existsUnique_cutValue A.order A.nodes A.marks A.childSupply nx near
    let d : OrderPoint M := ⟨t,ht.inOrder⟩
    have low := high t ht
    exact .inr ⟨d, ht, m, g z, b, transport z d (ht.similarity A.nodes A.marks a low),
      (CutAgreement.lt A B e d (m+1)).mpr low⟩

/-- The enlargement step of exceptional matching once the comparison
centers have been included. The center at each level may be chosen
independently. Vertices, weights and maps are handled by the full S5
scheme. The result is closed on both sides. -/
theorem Laws.extend_with_centers {h m : ℕ} {P Q : Set M} {f : P → N}
    (B : Laws N) (A : Laws M) (e : ThresholdIso A.order B.order)
    (pos : 0 < h) (fin : Q.Finite) (sub : P ⊆ Q) (root : ClosedThrough h P)
    (closed : ClosedThrough h Q) (keep : ∀ x ∈ Q, Retained h x)
    (mf : (Restriction.diagram h (Subtype.val : P → M)).Matches f)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = (e.toEquiv ⟨a.val,ha⟩).val)
    (centers : ∀ i < h, ∃ z : P, Projected i m z.val ∧ Projected i m (f z))
    (anchors : ∀ i < h, NearLevel M i → ∃ u : P, Near i u.val ∧ Near i (f u))
    (high : ∀ x ∈ Q, ∀ i d, HasCutValue A.order i x d → Below d (A.order.value (m+1))) :
    ∃ g : Q → N, (Restriction.diagram h (Subtype.val : Q → M)).Matches g ∧
      (∀ a : P, g ⟨a.val, sub a.property⟩ = f a) ∧
      (∀ a : Q, ∀ ha : InOrder a.val, g a = (e.toEquiv ⟨a.val,ha⟩).val) ∧
      ClosedThrough h (Set.range g) ∧
      ∀ x : Q, ∀ i < h, Node i x.val → CutAgreement e i x.val (g x) := by
  obtain ⟨g,mg,old,orders,img⟩ := B.extend_many_in_models A pos fin sub root closed keep mf
    (e.orderMatchThrough h) agree
  refine ⟨g,mg,old,orders,img,?_⟩
  intro x i hi nx
  obtain ⟨z, a, b⟩ := centers i hi
  let w : Q := ⟨z.val,sub z.property⟩
  have eq : g w = f z := old z
  refine cutAgreement_of_center A B e closed mg orders hi x w nx a ?_ ?_ (high _ x.property i)
  · rwa [eq]
  · intro near
    obtain ⟨u,nu,fu⟩ := anchors i hi ⟨x.val,near⟩
    exact ⟨⟨u.val, sub u.property⟩, nu, (old u).symm ▸ fu⟩

/-- One matched near node at the top of the old diagram suffices to
extend over any closed enlargement of the same height. Its parents
serve as comparison centers at every lower level. -/
theorem Laws.extend_below_near {h : ℕ} {P Q : Set M} {f : P → N}
    (B : Laws N) (A : Laws M) (e : ThresholdIso A.order B.order)
    (pos : 0 < h) (fin : Q.Finite) (sub : P ⊆ Q) (root : ClosedThrough h P)
    (closed : ClosedThrough h Q) (keep : ∀ x ∈ Q, Retained h x)
    (mf : (Restriction.diagram h (Subtype.val : P → M)).Matches f)
    (agree : ∀ a : P, ∀ ha : InOrder a.val, f a = (e.toEquiv ⟨a.val,ha⟩).val)
    (z : P) (nz : Near (h-1) z.val) (nf : Near (h-1) (f z)) :
    ∃ g : Q → N, (Restriction.diagram h (Subtype.val : Q → M)).Matches g ∧
      (∀ a : P, g ⟨a.val, sub a.property⟩ = f a) ∧
      (∀ a : Q, ∀ ha : InOrder a.val, g a = (e.toEquiv ⟨a.val,ha⟩).val) ∧
      ClosedThrough h (Set.range g) ∧
      ∀ x : Q, ∀ i < h, Node i x.val → CutAgreement e i x.val (g x) := by
  have down (i j : ℕ) (ij : i ≤ j) : j < h → ∀ y : P, Near j y.val → Near j (f y) →
      ∃ u : P, Near i u.val ∧ Near i (f u) := by
    induction j, ij using Nat.le_induction with
    | base => exact fun _ y a b => ⟨y,a,b⟩
    | succ j _ ih =>
      intro hj y a b
      obtain ⟨p, par⟩ := (A.nodes.parent j y.val a.node).exists
      let u : P := ⟨p, root.parent j hj _ y.property _ par⟩
      have t := (Restriction.parent_iff h (Subtype.val : P → M) j y u).mpr ⟨hj,par⟩
      rw [Restriction.eq_diagram rfl mf] at t
      have fp := ((Restriction.parent_iff h f j y u).mp t).2
      exact ih (by omega) u (a.parent A.nodes A.marks par) (b.parent B.nodes B.marks fp)
  have anchor (i) (hi : i < h) := down i (h-1) (by omega) (by omega) z nz nf
  obtain ⟨m,big,high⟩ := exists_level_above_cutValues A.order A.nodes A.marks fin h
  refine B.extend_with_centers (m := m) A e pos fin sub root closed keep mf agree ?_
    (fun i hi _ => anchor i hi) (fun x hx i d v => (high m le_rfl x hx i d v).2)
  intro i hi
  obtain ⟨u,a,b⟩ := anchor i hi
  exact ⟨u, a m (by omega), b m (by omega)⟩

end VCSimpler.FO.Auxiliary
