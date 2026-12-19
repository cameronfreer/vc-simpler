module

public import VCSimpler.FO.AuxiliaryCutSteps
public import VCSimpler.FO.AuxiliaryCutAdvanceCover
public import VCSimpler.FO.AuxiliaryCutAdvanceBase
public import VCSimpler.FO.AuxiliaryCutAdvanceMap
public import VCSimpler.FO.AuxiliaryCutLiftConcreteStrategy

public import VCSimpler.FO.WideOrderView

/-! # Extending a cut without a global order isomorphism

Choose the late level first. There are then only finitely many order
values in its continuation, and the map on the orders grows to cover
them. The same vertex bijections work for either choice of order data.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideOrder

open FirstOrder FirstOrder.Language Finset Restriction FiniteClosure
open scoped Classical
open CutLift.Concrete (Level Core)
open Survival Survival.StableMatch Unsigned.System UnsignedCode

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : WideOrder A.order B.order} (C : Cut A B c d hp hq e)

structure Advanced (C : Cut A B c d hp hq e) {k : ℕ} (r : Fin k → Run p) (t : Fin k → Run q)
    (i : ℕ) where
  order : WideOrder A.order B.order
  f : continuation C.dom p (univ.image r) i → N
  matched : (diagram (i+1) (Subtype.val : continuation C.dom p (univ.image r) i → M)).Matches f
  orders : order.Agrees f
  path : ∀ x, x.val = p i → f x = q i
  old : ∀ x, ∀ hx : x.val ∈ C.dom, f x = C.map ⟨x.val,hx⟩
  top : ↥(places r i) ≃ ↥(places t i)
  carries : Carries (edges r i) (edges t i) top
  agrees : ∀ x, ∀ hx : x.val ∈ places r i, f x = (top ⟨x.val,hx⟩).val

def Advance (A : Laws M) (B : Laws N) (c : A.order.Cofinal) (d : B.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    (hp : MarkedPath p) (hq : MarkedPath q) (e : WideOrder A.order B.order) : Prop :=
  ∀ (C : Cut A B c d hp hq e) (m : BlockMatch (system (l := A) c hp) (system (l := B) d hq)),
    C.block ≤ m → ∀ (r : Fin m.size → Run p) (t : Fin m.size → Run q),
    (∀ x, Survival.point A (r x) = m.left x) → (∀ x, Survival.point B (t x) = m.right x) →
    ∀ k, ∃ i ≥ k, Nonempty (Advanced C r t i)

theorem Cut.finish {k i : ℕ} (r : Fin k → Run p) (t : Fin k → Run q)
    (hi : C.height < i) (w : ℕ → Level M N)
    (start : w C.height = C.first)
    (mid : ∀ j, C.height ≤ j → j < i → C.At j (w j))
    {Q : Data (Fin k)}
    (l : Realized A (i+1) Q (edges r i) (w i).left)
    (b : Realized B (i+1) Q (edges t i) (w i).right)
    (top : Carries (edges r i) (edges t i) (w i).equiv)
    (old : Carries (edges C.r i) (edges C.t i) (w i).equiv)
    (sub : (places C.r i : Set M) ⊆ places r i)
    (sub' : (places C.t i : Set N) ⊆ places t i) :
    Nonempty (Advanced C r t i) := by
  let D := continuation C.dom p (univ.image r) i
  obtain ⟨u,_,mu,total⟩ := continuation_orders C.matched c C.left.fin (univ.image r) i
  let E : Core.Pairs C := {
    rel := u.rel
    typed := fun _ _ h => u.typed h
    pair := fun _ _ _ _ x y => u.pair x y
    point := u.point
    old := fun a _ _ h => mu.order_eq a h
    inj := mu.matched.1
    path := C.path_eq }
  have inc : C.dom ⊆ D := fun _ hx => subset_carrier _ _ (Or.inr (Or.inl hx))
  have vert (j) (hj : C.height ≤ j) (le : j ≤ i) :
      (∀ x ∈ (w j).left, Vertex j x) ∧ (∀ y ∈ (w j).right, Vertex j y) := by
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨l.vertices,b.vertices⟩
    obtain ⟨_,a,b',_⟩ := mid j hj lt
    exact ⟨a.vertices,b'.vertices⟩
  have fh : ∀ a : C.dom, ∀ hx : a.val ∈ (w C.height).left,
      C.map a = ((w C.height).equiv ⟨a.val,hx⟩).val := by
    rw [start]
    exact C.agrees
  have cover : ∀ x ∈ D, x ∈ C.dom ∨ InOrder x ∨
      ∃ j, C.height < j ∧ j ≤ i ∧ (x = p j ∨ x ∈ (w j).left) := by
    intro x hx
    rcases C.cover r hi sub x hx with u | u | ⟨j,hj,ji,mem⟩
    · exact Or.inl u
    · exact Or.inr (Or.inl u)
    refine Or.inr (Or.inr ⟨j,hj,ji,?_⟩)
    rcases ji.eq_or_lt with eq | lt
    · subst j
      rw [← l.cover]
      rw [ite_eq_left rfl] at mem
      exact mem
    obtain ⟨_,a,_⟩ := mid j hj.le lt
    rw [← a.cover]
    rw [ite_eq_right lt.ne] at mem
    exact mem
  obtain ⟨m,inj,keep,orders,high,al,path,agree⟩ := E.map_exists (D := D) total hi
    (fun j => (w j).left) (fun j => (w j).right) (fun j => (w j).equiv)
    (fun j hj le => (vert j hj le).1) (fun j hj le => (vert j hj le).2)
    (by rw [start]; rfl) (by rw [start]; rfl) fh cover
  have base := mu.base (d := u) inj inc keep orders high
  have mt := Core.last mid hi l b top old sub sub' al base
  have aux : ∀ W Z (g : ↥(W : Finset M) ≃ ↥(Z : Finset N)), places r i = W →
      places t i = Z → Carries (edges r i) (edges t i) g →
      (∀ x : D, ∀ hx : x.val ∈ W, m x = (g ⟨x.val,hx⟩).val) →
      Nonempty (Advanced C r t i) := by
    rintro _ _ g rfl rfl car ag
    exact ⟨⟨u,m,mt,orders,path,keep,g,car,ag⟩⟩
  exact aux _ _ (w i).equiv l.cover b.cover top agree

theorem continuation_exists : Advance A B c d hp hq e := by
  intro C m le r t hr ht k
  obtain ⟨a,ha⟩ := C.advance_vertices_realized m le r t hr ht
  obtain ⟨u,start,mid⟩ := C.intermediate
  let i := max (C.height+1) (max a k)
  have hi : C.height < i := Nat.le_max_left (C.height+1) (max a k)
  obtain ⟨Q,g,l,b,top,old,sub,sub'⟩ := ha i ((le_max_left _ _).trans (le_max_right _ _))
  let z : Level M N := ⟨_,_,g⟩
  let w := fun j => if j = i then z else u j
  refine ⟨i,(le_max_right _ _).trans (le_max_right _ _),C.finish r t hi w
    (by simpa only [w,ite_eq_right hi.ne] using start)
    (fun j hj lt => by simpa only [w,ite_eq_right lt.ne] using mid j hj)
    (Q := Q) ?_ ?_ ?_ ?_ sub sub'⟩
  · simpa only [w,ite_eq_left rfl,z] using l
  · simpa only [w,ite_eq_left rfl,z] using b
  · unfold w; rw [ite_eq_left rfl]; exact top
  · unfold w; rw [ite_eq_left rfl]; exact old

end VCSimpler.FO.Auxiliary.WideOrder
