module

public import VCSimpler.FO.AuxiliaryCutLiftConcrete

/-! # Atomic agreement and reversal of matched cuts -/

@[expose] public section

namespace VCSimpler.FO

namespace Auxiliary.CutLift.Concrete

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival Survival.StableMatch Restriction Unsigned.System

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ThresholdIso A.order B.order}

namespace Cut

open FirstOrder.Language.Structure

private theorem marked (C : Cut A B c d hp hq e) (i : ℕ) (x : C.dom) :
    Marked i (C.map x) ↔ Marked i x.val := by
  have same := eq_diagram rfl (C.matched.all_heights C.left.keep (i+1))
  have node : Node i (C.map x) ↔ Node i x.val := by
    have eq := Restriction.node_iff (i+1) C.map i x
    rw [← same, Restriction.node_iff] at eq
    simpa only [Nat.lt_succ_self,true_and] using eq.symm
  by_cases n : Node i x.val
  · have hi : i ≤ C.height := by
      rcases C.left.keep _ x.property with o | ⟨j,hj,v⟩ | ⟨j,_,v⟩
      · exact (A.order.disjoint (.nodes i) .order (by simp) _ n o).elim
      · by_contra bad
        exact A.order.disjoint (.nodes i) (.nodes j) (by simp; omega) _ n v
      · exact (A.order.disjoint (.nodes i) (.vertices j) (by simp) _ n v).elim
    exact ((C.matched.cuts x i hi n).marked_iff A B).symm
  exact iff_of_false (fun t => n (node.mp (B.marks.typed _ _ t)))
    (fun t => n (A.marks.typed _ _ t))

/-- Cut agreement recovers the marked predicates, even for symbols
outside the stock used when constructing this stage. -/
theorem atom (C : Cut A B c d hp hq e) (s : Σ k, lang.Relations k) (a : Fin s.1 → C.dom) :
    RelMap s.2 (C.map ∘ a) ↔ RelMap s.2 (Subtype.val ∘ a) := by
  by_cases um : Unmarked s.2.val.1 s.2.val.2
  · exact (C.matched.all_heights C.left.keep s.2.val.1).2
      ⟨s,(mem_unmarkedSymbols _ _).mpr ⟨le_rfl,um⟩⟩ a
  have mark : ∃ i, s = ⟨1,markSymbol i⟩ := by
    rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
    change ¬ Unmarked i r at um
    match i with
    | 0 => exact (um trivial).elim
    | 1 =>
      obtain rfl : r = UnsignedCode.Level.marked := not_not.mp um
      exact ⟨0,rfl⟩
    | i+2 =>
      obtain rfl : r = Sum.inl UnsignedCode.Level.marked := not_not.mp um
      exact ⟨i+1,rfl⟩
  obtain ⟨i,rfl⟩ := mark
  change RelMap (markSymbol i) (C.map ∘ a) ↔ RelMap (markSymbol i) (Subtype.val ∘ a)
  rw [show C.map ∘ a = ![C.map (a 0)] by funext j; fin_cases j; rfl,
    show Subtype.val ∘ a = ![(a 0).val] by funext j; fin_cases j; rfl]
  exact C.marked i _


noncomputable def view (C : Cut A B c d hp hq e) :
    CutLift.Match M N (system (l := A) c hp) (system (l := B) d hq) :=
  CutLift.Match.ofMap C.left.fin C.map C.matched.matched.1
    (fun x => ⟨(Exceptional.named_iff _).mpr ⟨_,C.left.keep _ x.property⟩,
      (Exceptional.named_iff _).mpr ⟨_,C.right.keep _ (Set.mem_range_self x)⟩⟩)
    (fun {k} r => C.atom ⟨k,r⟩) C.block

theorem view_rel (C : Cut A B c d hp hq e) (x : M) (y : N) :
    C.view.rel x y ↔ ∃ hx : x ∈ C.dom, C.map ⟨x,hx⟩ = y := Iff.rfl

theorem path_eq (C : Cut A B c d hp hq e) (i) (hi : i ≤ C.height) :
    C.map ⟨p i,C.left.path i hi⟩ = q i := by
  have n := hp.near A.marks i
  exact (((C.matched.cuts ⟨p i,C.left.path i hi⟩ i hi n.node).near_iff A B).mp n).unique
    (hq.near B.marks i) B.order B.nodes B.marks d

theorem reverse (C : Cut A B c d hp hq e) :
    ∃ D : Cut B A d c hq hp e.symm, D.view = C.view.flip := by
  let _ : Finite C.dom := C.left.fin.to_subtype
  let g : Set.range C.map → M := fun y => y.property.choose.val
  have inv (x : C.dom) (hx : C.map x ∈ Set.range C.map) : g ⟨C.map x,hx⟩ = x.val :=
    congrArg Subtype.val (C.matched.matched.1 hx.choose_spec)
  have ran : Set.range g = C.dom := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property.choose.property
    · intro hx
      exact ⟨⟨_,Set.mem_range_self (f := C.map) ⟨x,hx⟩⟩,inv _ _⟩
  have mg : (diagram (C.height+1) (Subtype.val : Set.range C.map → N)).Matches g := by
    constructor
    · intro x y xy
      have eq : x.property.choose = y.property.choose := Subtype.ext xy
      exact Subtype.ext (x.property.choose_spec.symm.trans
        ((congrArg C.map eq).trans y.property.choose_spec))
    · intro r a
      let u : Fin r.val.1 → C.dom := fun j => (a j).property.choose
      have eq : C.map ∘ u = Subtype.val ∘ a := funext fun j => (a j).property.choose_spec
      have t := C.matched.matched.2 r u
      change RelMap r.val.2 (C.map ∘ u) ↔ RelMap r.val.2 (Subtype.val ∘ u) at t
      rw [eq] at t
      exact t.symm
  have good : Exceptional.Match B A e.symm C.height (Set.range C.map) g := by
    refine ⟨C.right.closed,mg,?_,?_⟩
    · rintro ⟨_,x,rfl⟩ hy
      let y : OrderPoint N := ⟨C.map x,hy⟩
      refine (inv x _).trans ((C.matched.order_eq x (e.toEquiv.symm y)).mpr ?_)
      rw [Equiv.apply_symm_apply]
    · rintro ⟨_,x,rfl⟩ i hi n
      have v := (Restriction.node_iff _ C.map i x).mpr ⟨Nat.lt_succ_of_le hi,n⟩
      rw [← eq_diagram rfl C.matched.matched] at v
      have nx := ((Restriction.node_iff _ _ _ _).mp v).2
      rw [inv x (Set.mem_range_self _)]
      rcases C.matched.cuts x i hi nx with ⟨a,b⟩ | ⟨z,a,b⟩
      · exact .inl ⟨b,a⟩
      · exact .inr ⟨e.toEquiv z,b,by
          change HasCutValue A.order i x.val (e.toEquiv.symm (e.toEquiv z)).val
          rwa [Equiv.symm_apply_apply]⟩
  have rev : Carries (edges C.t C.height) (edges C.r C.height) C.top.symm := by
    constructor
    intro i x
    have a := C.carries.inc i (C.top.symm x)
    rw [Equiv.apply_symm_apply] at a
    exact a.symm
  have matchTop (x : Set.range C.map) (hx : x.val ∈ places C.t C.height) :
      g x = (C.top.symm ⟨x.val,hx⟩).val := by
    let y := C.top.symm ⟨x.val,hx⟩
    have mem : y.val ∈ C.dom := by
      have ym : y.val ∈ supportAt (univ.image C.r) C.height := by
        rw [← places_eq]; exact y.property
      exact (C.left.vertices _ (supportAt_vertex A _ _ ym)).mpr ym
    have eq : C.map ⟨y.val,mem⟩ = x.val := (C.agrees _ y.property).trans
      (congrArg Subtype.val (C.top.apply_symm_apply _))
    exact congrArg Subtype.val (C.matched.matched.1 (x.property.choose_spec.trans eq.symm))
  let D : Cut B A d c hq hp e.symm :=
    ⟨C.block.flip,C.t,C.r,C.ht,C.hr,C.height,_,g,C.right,by rw [ran]; exact C.left,good,
      fun i hi => by obtain ⟨P,l,r⟩ := C.stable i hi; exact ⟨P,r,l⟩,
      C.rightStep,C.leftStep,C.top.symm,rev,matchTop⟩
  refine ⟨D,?_⟩
  have eq : D.view.rel = C.view.flip.rel := by
    funext y x
    apply propext
    change (∃ hy : y ∈ Set.range C.map, g ⟨y,hy⟩ = x) ↔ ∃ hx : x ∈ C.dom, C.map ⟨x,hx⟩ = y
    constructor
    · rintro ⟨hy,rfl⟩
      exact ⟨hy.choose.property,hy.choose_spec⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨Set.mem_range_self _,inv _ _⟩
  have ext {s : Unsigned.System (Point B q)} {t : Unsigned.System (Point A p)}
      (u v : CutLift.Match N M s t) (rel : u.rel = v.rel) (b : u.block = v.block) : u = v := by
    cases u; cases v; congr
  exact ext _ _ eq rfl

end Cut

def Good (A : Laws M) (B : Laws N) (c : A.order.Cofinal) (d : B.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    (hp : MarkedPath p) (hq : MarkedPath q) (e : ThresholdIso A.order B.order)
    (m : CutLift.Match M N (system (l := A) c hp) (system (l := B) d hq)) : Prop :=
  ∃ C : Cut A B c d hp hq e, C.view = m

theorem good_flip (m : CutLift.Match M N (system (l := A) c hp) (system (l := B) d hq)) :
    Good A B c d hp hq e m ↔ Good B A d c hq hp e.symm m.flip := by
  constructor
  · rintro ⟨C,rfl⟩
    exact C.reverse
  · rintro ⟨C,h⟩
    obtain ⟨D,hd⟩ := C.reverse
    rw [h,CutLift.Match.flip_flip] at hd
    exact ⟨D,hd⟩

end Auxiliary.CutLift.Concrete

end VCSimpler.FO
