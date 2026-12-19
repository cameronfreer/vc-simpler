module

public import VCSimpler.FO.AuxiliaryFiniteIso
public import VCSimpler.FO.AuxiliaryOrderIso
import Mathlib.Order.CountableDenseLinearOrder

/-! # Realizing the order root of a finite diagram -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FiniteGraphAge

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction UnsignedCode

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

private noncomputable abbrev linear (o : FiniteOrderLaws h A) : LinearOrder (Pt A) := by
  let r (x y : Pt A) := Below x.val y.val
  have sto : IsStrictTotalOrder (Pt A) r := {
    irrefl := fun x => o.irrefl x
    trans := fun x y z => o.trans x y z
    trichotomous := fun x y h k => Subtype.ext
      ((o.linear _ _ x.property y.property).resolve_right (fun e => e.elim h k)) }
  exact @linearOrderOfSTO (Pt A) r sto (Classical.decRel _)


private theorem orders [Finite A] (l : FiniteOrderLaws h A) (r : OrderLaws B) :
    ∃ u : Pt A → B, OrderMatchThrough h u := by
  classical
  let := linear l
  let : DecidableEq (Pt A) := (linear l).toDecidableEq
  let := r.asLinearOrder
  obtain ⟨dense,lo,hi,mono⟩ := r.orderProperties
  let : Nonempty (OrderPoint B) := ⟨r.point 0⟩
  let t (i : Fin (h+1)) : Pt A := ⟨_,l.threshold_mem i _ (l.singleton i (by omega)).choose_spec.1⟩
  have th (i : Fin (h+1)) : Threshold i (t i).val := (l.singleton i (by omega)).choose_spec.1
  have inc : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i =>
    l.increasing i i.isLt _ _ (th i.castSucc) (th i.succ)
  let S := Finset.univ.image t
  have pre (x : S) : ∃ i, t i = x.val := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp x.property
    exact ⟨i,e⟩
  choose j hj using pre
  let v (x : S) := r.point (j x).val
  have mv : StrictMono v := by
    intro x y lt
    apply mono
    exact show j x < j y from inc.lt_iff_lt.mp (by rw [hj,hj]; exact lt)
  let T := (Set.finite_univ (α := Pt A)).toFinset
  obtain ⟨g,old⟩ := extendOrder S (OrderEmbedding.ofStrictMono v mv) T
  let e (x : Pt A) : (T ∪ S : Finset (Pt A)) := ⟨x, Finset.mem_union_left _ (by simp [T])⟩
  let u (x : Pt A) := (g (e x)).val
  have inj : Function.Injective u := fun x y eq =>
    congrArg Subtype.val (g.injective (Subtype.ext eq : g (e x) = g (e y)))
  refine ⟨u,inj,fun x => (g (e x)).property,fun x y => g.lt_iff_lt,?_⟩
  intro i hi x
  let a : Fin (h+1) := ⟨i,by omega⟩
  let b : S := ⟨t a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have eq : u (t a) = r.value i := by
    have z : g (e (t a)) = v b := old b _
    unfold u
    rw [z]
    exact congrArg (fun k : Fin (h+1) => r.value k.val) (inc.injective (hj b) : j b = a)
  rw [r.threshold_iff,← eq,inj.eq_iff]
  exact ⟨fun e => e.symm ▸ th a,fun hx => Subtype.ext ((l.singleton i hi).unique hx (th a))⟩

private structure Listing (h : ℕ) (I A : Type) [lang.Structure A] where
  laws : FiniteLaws h A MapBlockLaws
  val : I → A
  mem : ∀ i, InOrder (val i)

namespace Listing

variable {I : Type}

private theorem noVertex (p : Listing h I A) (x : I) {n : ℕ} : ¬ Vertex n (p.val x) :=
  p.laws.order.disjoint .order (.vertices n) (by simp) _ (p.mem x)

private theorem noNode (p : Listing h I A) (x : I) {n : ℕ} : ¬ Node n (p.val x) :=
  p.laws.order.disjoint .order (.nodes n) (by simp) _ (p.mem x)

private def Sends (p : Listing h I A) (q : Listing h I B) {k : ℕ} (s : lang.Relations k) : Prop :=
  ∀ t : Fin k → I, RelMap s (p.val ∘ t) → RelMap s (q.val ∘ t)

private theorem one (p : Listing h I A) (q : Listing h I B) (s : lang.Relations 1)
    (f : ∀ x, RelMap s ![p.val x] → RelMap s ![q.val x]) : p.Sends q s := by
  intro t
  rw [show p.val ∘ t = ![p.val (t 0)] by funext j; fin_cases j; rfl,
    show q.val ∘ t = ![q.val (t 0)] by funext j; fin_cases j; rfl]
  exact f _

private theorem two (p : Listing h I A) (q : Listing h I B) (s : lang.Relations 2)
    (f : ∀ x y, RelMap s ![p.val x,p.val y] → RelMap s ![q.val x,q.val y]) : p.Sends q s := by
  intro t
  rw [show p.val ∘ t = ![p.val (t 0),p.val (t 1)] by funext j; fin_cases j <;> rfl,
    show q.val ∘ t = ![q.val (t 0),q.val (t 1)] by funext j; fin_cases j <;> rfl]
  exact f _ _

private theorem sendsSim (p : Listing h I A) (q : Listing h I B) (i : ℕ) :
    p.Sends q (similaritySymbol i) := by
  intro t ht
  rw [show p.val ∘ t = ![p.val (t 0),p.val (t 1),p.val (t 2)] by
    funext j; fin_cases j <;> rfl] at ht
  exact (p.noNode (t 0) (p.laws.nodes.similarity_typed i (p.val (t 0)) (p.val (t 1)) (p.val (t 2)) ht).1).elim

private theorem sendsWt (p : Listing h I A) (q : Listing h I B) (i : ℕ) :
    p.Sends q (weightSymbol i) := by
  intro t ht
  rw [show p.val ∘ t = ![p.val (t 0),p.val (t 1),p.val (t 2)] by
    funext j; fin_cases j <;> rfl] at ht
  exact (p.noVertex (t 0)
    (p.laws.weights.typed i (p.val (t 0)) (p.val (t 1)) (p.val (t 2)) ht).1).elim

private theorem sendsTable (p : Listing h I A) (q : Listing h I B) (n : ℕ) [NeZero n] :
    p.Sends q (ForRule.tableSymbol .factorial n) := by
  intro t ht
  let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)⟩
  exact (p.noVertex (t (RowTyping.pos n 0 j)) ((p.laws.typing.raw (n := n) _ ht).vertex 0 j)).elim

private theorem sendsTransfer (p : Listing h I A) (q : Listing h I B) (n : ℕ) [NeZero n] (hn : n < h) :
    p.Sends q (transferSymbol n) := by
  intro t ht
  obtain ⟨z,a,y,_,eq,_,_,input,_⟩ := (p.laws.maps n hn).raw_typed _ ht
  let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)⟩
  let k := Fin.castAdd (width (n+1)) (Fin.natAdd 1 j)
  have e : a j = p.val (t k) := by
    simpa only [k,transferPack,Fin.append_left,Fin.append_right,Function.comp_apply] using
      congrFun eq k
  exact (p.noVertex (t k) (e ▸ input.2.1 j : Vertex (n-1) (p.val (t k)))).elim


private theorem sends (p : Listing h I A) (q : Listing h I B)
    (lt : ∀ x y, Below (p.val x) (p.val y) → Below (q.val x) (q.val y))
    (c : ∀ i ≤ h, ∀ x, Threshold i (p.val x) → Threshold i (q.val x))
    (s : Σ k, lang.Relations k) (hs : s ∈ unmarkedSymbols h) : p.Sends q s.2 := by
  have th (i) (hi : i ≤ h) : p.Sends q (thresholdSymbol i) := p.one q _ (c i hi)
  have nds (i) : p.Sends q (SortTag.nodes i).symbol :=
    p.one q _ fun x hx => (p.noNode x (n := i) hx).elim
  have vert (i) : p.Sends q (SortTag.vertices i).symbol :=
    p.one q _ fun x hx => (p.noVertex x (n := i) hx).elim
  rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
  obtain ⟨hi,um⟩ : i ≤ h ∧ Unmarked i r := (mem_unmarkedSymbols h _).mp hs
  match i,r with
  | 0,.order => exact p.one q SortTag.order.symbol fun x _ => q.mem x
  | 0,.lt => exact p.two q ltSymbol lt
  | 0,.initial => exact th 0 hi
  | 1,.constant => exact th 1 hi
  | 1,.nodes => exact nds 0
  | 1,.vertices => exact vert 0
  | 1,.marked => exact (um rfl).elim
  | 1,.similarity => exact p.sendsSim q 0
  | 1,.weight => exact p.sendsWt q 0
  | 1,.table => exact p.sendsTable q 1
  | i+2,.inl .constant => exact th (i+2) hi
  | i+2,.inl .nodes => exact nds (i+1)
  | i+2,.inl .vertices => exact vert (i+1)
  | _+2,.inl .marked => exact (um rfl).elim
  | i+2,.inl .similarity => exact p.sendsSim q (i+1)
  | i+2,.inl .weight => exact p.sendsWt q (i+1)
  | i+2,.inl .table => exact p.sendsTable q (i+2)
  | i+2,.inr .parent => exact p.two q (parentSymbol i) fun x y par =>
      (p.noNode x (p.laws.nodes.parent_typed i (p.val x) (p.val y) par).1).elim
  | i+2,.inr .transport => exact p.sendsTransfer q (i+1) hi

end Listing

private theorem closed (l : FiniteLaws h A MapBlockLaws) :
    ClosedThrough h {x : A | InOrder x} := by
    let p : Listing h (Pt A) A := ⟨l,Subtype.val,fun x => x.property⟩
    constructor
    · intro i _ x hx y par
      exact (p.noNode ⟨x,hx⟩ (l.nodes.parent_typed i x y par).1).elim
    · intro n _ hn z hz a _ y tr
      obtain ⟨_,nz,_⟩ := (l.maps n hn).typed z a y tr
      exact (p.noNode ⟨z,hz⟩ nz).elim
    · exact fun i _ x => l.order.threshold_mem i x
    · exact fun i _ x _ y _ z s => (l.nodes.similarity_typed i x y z s).2.2.2
    · exact fun i _ x _ y _ z s => (l.weights.typed i x y z s).2.2.2

/-- Density places the finite order over all its constants. S5 then supplies
the other retained elements. -/
theorem realize_unmarked [Finite A] (pos : 0 < h) (l : FiniteLaws h A MapBlockLaws)
    (keep : ∀ x : A, Retained h x) (r : Laws B) :
    ∃ g : A → B, (diagram h (id : A → A)).Matches g := by
  obtain ⟨u,m⟩ := orders l.order r.order
  let P : Set A := {x | InOrder x}
  let p : Listing h P A := ⟨l,Subtype.val,fun x => x.property⟩
  let q : Listing h P B := ⟨r.finiteLaws_through h,u,m.mem⟩
  have root := closed l
  have matchRoot : (diagram h (Subtype.val : P → A)).Matches u :=
    ⟨m.injective,fun s t =>
      ⟨q.sends p (fun x y => (m.below x y).mp) (fun i hi x => (m.threshold i hi x).mp)
        s.val s.property t,
       p.sends q (fun x y => (m.below x y).mpr) (fun i hi x => (m.threshold i hi x).mpr)
        s.val s.property t⟩⟩
  obtain ⟨g,mg,_⟩ := r.extend_many_same_order pos l keep root (fun _ o => o) matchRoot
  exact ⟨g,mg⟩

end VCSimpler.FO.Auxiliary.FiniteGraphAge
