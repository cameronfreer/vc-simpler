module

public import VCSimpler.FO.AuxiliaryCutSteps
public import VCSimpler.FO.AuxiliaryCutAdvanceCover
public import VCSimpler.FO.AuxiliaryCutAdvanceBase
public import VCSimpler.FO.AuxiliaryCutAdvanceMap
public import VCSimpler.FO.AuxiliaryCutLiftConcreteStrategy

/-! # Extending matched cuts to an arbitrarily late level -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.CutLift.Concrete

open FirstOrder FirstOrder.Language Finset Restriction FiniteClosure
open scoped Classical
open Survival Survival.StableMatch Unsigned.System UnsignedCode

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ThresholdIso A.order B.order} (C : Cut A B c d hp hq e)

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
  have fin : D.Finite := carrier_finite A.toLocalLaws _
    ((C.left.fin.union (Finset.finite_toSet _)).insert _)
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
  obtain ⟨m,inj,keep,orders,high,al,path,agree⟩ := C.map_exists hi
    (fun j => (w j).left) (fun j => (w j).right) (fun j => (w j).equiv)
    (fun j hj le => (vert j hj le).1) (fun j hj le => (vert j hj le).2)
    (by rw [start]; rfl) (by rw [start]; rfl) fh cover
  have base := C.base fin m inj inc keep orders high
  have mt := Cut.last mid hi l b top old sub sub' al base
  have aux : ∀ W Z (g : ↥(W : Finset M) ≃ ↥(Z : Finset N)), places r i = W →
      places t i = Z → Carries (edges r i) (edges t i) g →
      (∀ x : D, ∀ hx : x.val ∈ W, m x = (g ⟨x.val,hx⟩).val) →
      Nonempty (Advanced C r t i) := by
    rintro _ _ g rfl rfl car ag
    exact ⟨⟨m,mt,orders,path,keep,g,car,ag⟩⟩
  exact aux _ _ (w i).equiv l.cover b.cover top agree

theorem continuation_exists : Continuation := by
  intro M N _ _ _ _ _ _ A B c d p q _ _ hp hq e C m le r t hr ht k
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

theorem cutExtension : CutLift.Extension := extension continuation_exists

end VCSimpler.FO.Auxiliary.CutLift.Concrete
