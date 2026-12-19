module

public import VCSimpler.FO.WideCut
public import VCSimpler.FO.WideOrderAtom
public import VCSimpler.FO.WideOrderContinuation
public import VCSimpler.FO.WideOrderViewAlign
public import VCSimpler.FO.AuxiliaryCutTail

/-! # Viewing, reversing and starting cuts over partial order matches

A good block position has a witnessing cut and a witnessing order map.
Neither witness needs to be fixed for the entire game.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideOrder

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival Survival.StableMatch Restriction Unsigned.System

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : WideOrder A.order B.order}

namespace Cut

theorem atom (C : Cut A B c d hp hq e) (s : Σ k, lang.Relations k) (a : Fin s.1 → C.dom) :
    RelMap s.2 (C.map ∘ a) ↔ RelMap s.2 (Subtype.val ∘ a) :=
  C.matched.atom C.left.keep s a

/-- Forget the chosen partial order map and the representatives. -/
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

/-- Use the inverse on the finite image and transpose the order relation. -/
theorem reverse (C : Cut A B c d hp hq e) :
    ∃ D : Cut B A d c hq hp e.symm, D.view = C.view.flip := by
  obtain ⟨g,good,inv,ran⟩ := C.matched.reverse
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
        rw [← places_eq]
        exact y.property
      exact (C.left.vertices _ (supportAt_vertex A _ _ ym)).mpr ym
    have eq : C.map ⟨y.val,mem⟩ = x.val := (C.agrees _ y.property).trans
      (congrArg Subtype.val (C.top.apply_symm_apply _))
    have same : (⟨_,Set.mem_range_self (f := C.map) ⟨y.val,mem⟩⟩ : Set.range C.map) = x :=
      Subtype.ext eq
    exact (congrArg g same).symm.trans (inv _ _)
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
    · rintro ⟨⟨a,rfl⟩,rfl⟩
      rw [inv a (Set.mem_range_self _)]
      exact ⟨a.property,rfl⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨Set.mem_range_self _,inv _ _⟩
  have ext {s : Unsigned.System (Point B q)} {t : Unsigned.System (Point A p)}
      (u v : CutLift.Match N M s t) (rel : u.rel = v.rel) (b : u.block = v.block) : u = v := by
    cases u; cases v; congr
  exact ext _ _ eq rfl

end Cut

def Good (A : Laws M) (B : Laws N) (c : A.order.Cofinal) (d : B.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    (hp : MarkedPath p) (hq : MarkedPath q)
    (m : CutLift.Match M N (system (l := A) c hp) (system (l := B) d hq)) : Prop :=
  ∃ e : WideOrder A.order B.order, ∃ C : Cut A B c d hp hq e, C.view = m

theorem good_flip (m : CutLift.Match M N (system (l := A) c hp) (system (l := B) d hq)) :
    Good A B c d hp hq m ↔ Good B A d c hq hp m.flip := by
  constructor
  · rintro ⟨e,C,rfl⟩
    exact ⟨e.symm,C.reverse⟩
  · rintro ⟨e,C,h⟩
    obtain ⟨D,hd⟩ := C.reverse
    rw [h,CutLift.Match.flip_flip] at hd
    exact ⟨e.symm,D,hd⟩

/-- Begin with the empty block, matching the two paths and the named constants. -/
theorem initial (c : A.order.Cofinal) (d : B.order.Cofinal)
    (hp : MarkedPath p) (hq : MarkedPath q) :
    ∃ m, Good A B c d hp hq m ∧ m.block.size = 0 := by
  let e := constants A.order B.order
  let b := BlockMatch.empty (system (l := A) c hp) (system (l := B) d hq)
  let r : Fin b.size → Run p := Fin.elim0
  let t : Fin b.size → Run q := Fin.elim0
  have hr : ∀ x, Survival.point A (r x) = b.left x := fun x => Fin.elim0 x
  have ht : ∀ x, Survival.point B (t x) = b.right x := fun x => Fin.elim0 x
  obtain ⟨a,st⟩ := onMatch c d hp hq b r t hr ht
  obtain ⟨u,su⟩ := enumerated_steps c hp hr b.closed
  obtain ⟨v,sv⟩ := enumerated_steps d hq ht ((b.part _).mp b.closed)
  let k := max a (max u v)
  have em : supportAt (univ.image r) k = ∅ := by
    rw [show (univ : Finset (Fin b.size)) = ∅ by
      change (univ : Finset (Fin 0)) = ∅
      simp, image_empty]
    simp [supportAt]
  have en : supportAt (univ.image t) k = ∅ := by
    rw [show (univ : Finset (Fin b.size)) = ∅ by
      change (univ : Finset (Fin 0)) = ∅
      simp, image_empty]
    simp [supportAt]
  let P := Set.range (fun j : Fin (k+2) => A.order.value j.val) ∪
    Set.range (fun j : Fin (k+1) => p j.val)
  have ex (x : P) : ∃ y, Align A B e x.val y := by
    rcases x with ⟨_,⟨j,rfl⟩|⟨j,rfl⟩⟩
    · exact ⟨_,.inl (e.point j.val)⟩
    · exact ⟨_,.inr ⟨j.val,hp.near A.marks _,hq.near B.marks _⟩⟩
  choose f hf using ex
  have cl : ClosedThrough (k+1) P := by
    constructor
    · intro i hi x hx y par
      have nx := ((hf ⟨x,hx⟩).node (A.nodes.parent_typed i x y par).1).1
      exact .inr ⟨⟨i,by omega⟩,(hp.near A.marks i).unique (nx.parent A.nodes A.marks par)
        A.order A.nodes A.marks c⟩
    · intro n nz _ z _ a ha y tr
      obtain ⟨_,_,_,input,_⟩ := (A.maps n).typed _ _ _ tr
      let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos _)⟩
      exact ((hf ⟨_,ha (Set.mem_range_self j)⟩).noVertex _ (input.2.1 j)).elim
    · intro i hi t ht
      exact .inl ⟨⟨i,Nat.lt_succ_of_le hi⟩,((A.order.threshold_iff i t).mp ht).symm⟩
    · intro i _ x hx y hy t s
      obtain ⟨u,v,ne,_⟩ := A.nodes.similarity_typed _ _ _ _ s
      exact (ne (((hf ⟨_,hx⟩).node u).1.unique ((hf ⟨_,hy⟩).node v).1
        A.order A.nodes A.marks c)).elim
    · intro i _ x hx y _ t w
      exact ((hf ⟨_,hx⟩).noVertex _ (A.weights.typed _ _ _ _ w).1).elim
  have m : (diagram (k+1) (Subtype.val : P → M)).Matches f := by
    refine ⟨?_,fun s t => Align.atom c d s.val.2
      (a := Subtype.val ∘ t) (b := f ∘ t) (fun j => hf (t j))⟩
    intro x z eq
    exact Subtype.ext ((hf x).injective c (eq.symm ▸ hf z : Align A B e z.val (f x)))
  have left : FullCut p (univ.image r) k P := by
    refine ⟨(Set.finite_range _).union (Set.finite_range _),cl,?_,?_,?_,?_⟩
    · rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
      · exact .inl (A.order.value_mem _)
      · exact .inr (.inl ⟨_,j.isLt,(hp.near A.marks j.val).node⟩)
    · exact fun i hi => .inr ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
    · exact fun x hx n => ((hf ⟨x,hx⟩).node n).1.unique (hp.near A.marks k)
        A.order A.nodes A.marks c
    · intro x vx
      rw [em]
      exact iff_of_false (fun hx => (hf ⟨x,hx⟩).noVertex _ vx) (notMem_empty _)
  have top := left.path k le_rfl
  have eq := ((hf ⟨_,top⟩).node (hp.near A.marks k).node).2.unique
    (hq.near B.marks k) B.order B.nodes B.marks d
  obtain ⟨e',g,_,mg,_,right⟩ := fill (G := univ.image t) (e := e) left A B c hp hq Set.Subset.rfl cl m
    (fun x => (hf x).order) top eq (by simp [em]) (by simp [em]) (by simp [en])
  obtain ⟨_,_,_,f',car⟩ := st k (by omega)
  refine ⟨_,⟨e',⟨b,r,t,hr,ht,k,P,g,left,right,mg,?_,fun i hi => su i (by omega),
    fun i hi => sv i (by omega),f',car,?_⟩,rfl⟩,rfl⟩
  · intro i hi
    obtain ⟨P',l,h,_⟩ := st i (by omega)
    exact ⟨P',l,h⟩
  · simp [places_eq,em]

end VCSimpler.FO.Auxiliary.WideOrder
