module

public import VCSimpler.FO.AuxiliaryCofinal
public import VCSimpler.FO.AuxiliaryOrderIso
import Mathlib.Order.CountableDenseLinearOrder

/-! # Realizing a prescribed countable order with thresholds

First match the first two constants. Then align one more constant at a time
by an automorphism of the preceding finite reduct. Every formula becomes
constant in this sequence of presentations.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language
open Order Order.PartialIso

namespace Prescribe

variable {I J : Type} [LinearOrder I] [LinearOrder J]
  [Countable I] [Countable J] [DenselyOrdered I] [DenselyOrdered J]
  [NoMinOrder I] [NoMinOrder J] [NoMaxOrder I] [NoMaxOrder J]

theorem two {a b : I} {x y : J} (ab : a < b) (xy : x < y) :
    ∃ e : I ≃o J, e a = x ∧ e b = y := by
  classical
  let _ : Nonempty I := ⟨a⟩
  let _ : Nonempty J := ⟨x⟩
  let _ := (nonempty_encodable I).some
  let _ := (nonempty_encodable J).some
  let start : PartialIso I J := ⟨{(a,x),(b,y)},by
    intro p hp q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · simp
    · exact ((cmp_eq_lt_iff _ _).mpr ab).trans ((cmp_eq_lt_iff _ _).mpr xy).symm
    · rw [cmp_eq_cmp_symm]
      exact ((cmp_eq_lt_iff _ _).mpr ab).trans ((cmp_eq_lt_iff _ _).mpr xy).symm
    · simp⟩
  let d : I ⊕ J → Order.Cofinal (PartialIso I J) :=
    Sum.elim (definedAtLeft J) (definedAtRight I)
  let W := idealOfCofinals start d
  let f i := funOfIdeal i W (cofinal_meets_idealOfCofinals start d (.inl i))
  let g j := invOfIdeal j W (cofinal_meets_idealOfCofinals start d (.inr j))
  have cmpEq (i : I) (j : J) : cmp i (g j).val = cmp (f i).val j := by
    obtain ⟨p,hp,u⟩ := (f i).property
    obtain ⟨q,hq,v⟩ := (g j).property
    obtain ⟨m,_,l,r⟩ := W.directed _ hp _ hq
    exact m.property _ (l u) _ (r v)
  have fix {i j} (a : (i,j) ∈ start.val) : (f i).val = j := by
    obtain ⟨p,hp,u⟩ := (f i).property
    obtain ⟨m,_,l,r⟩ := W.directed _ hp _ (mem_idealOfCofinals start d)
    exact (cmp_eq_eq_iff _ _).mp ((m.property _ (l u) _ (r a)).symm.trans (cmp_self_eq_eq i))
  exact ⟨OrderIso.ofCmpEqCmp (fun i => (f i).val) (fun j => (g j).val)
    cmpEq, fix (by simp [start]),fix (by simp [start])⟩

open Cofinal

variable {M : Type} [lang.Structure M] [Countable M]

theorem prescribe (L : Laws M) (u : ℕ → M)
    (h0 : u 0 = L.order.value 0) (h1 : u 1 = L.order.value 1)
    (lt : ∀ i, Below (u i) (u (i+1))) :
    ∃ D : Tower M M, D.f 0 = Equiv.refl M ∧
      ∀ i, @Threshold M D.model i (u i) := by
  let F (n : ℕ) := {f : M ≃ M // (∀ a b, Below (f a) (f b) ↔ Below a b) ∧
    f (u (n+1)) = L.order.value (n+1)}
  have step (n : ℕ) (f : F n) :
      ∃ g : F (n+1), ∀ {k} (s : lang.Relations k), s.val.1 ≤ n+1 →
        ∀ a : Fin k → M, Structure.RelMap s (g.val ∘ a) ↔ Structure.RelMap s (f.val ∘ a) := by
    have h := (f.property.1 _ _).mpr (lt (n+1))
    rw [f.property.2] at h
    obtain ⟨b,hb,v,_⟩ := Cofinal.move L (Nat.succ_pos n) h (L.order.value_lt (Nat.lt_succ_self _))
    have ord (x y) : Below (b x) (b y) ↔ Below x y := by
      have a := hb ltSymbol (Nat.zero_le _) ![x,y]
      rw [show b ∘ ![x,y] = ![b x,b y] by funext j; fin_cases j <;> rfl] at a
      exact a
    exact ⟨⟨f.val.trans b,fun x y => (ord _ _).trans (f.property.1 x y),v⟩,
      fun s h a => hb s h (f.val ∘ a)⟩
  let seq : ∀ n, F n := Nat.rec ⟨Equiv.refl _,fun _ _ => Iff.rfl,h1⟩
    (fun n f => (step n f).choose)
  let D : Tower M M := ⟨fun n => (seq n).val,fun n _ s h a => (step n (seq n)).choose_spec s h a⟩
  refine ⟨D,rfl,?_⟩
  intro i
  cases i with
  | zero =>
    apply (D.unary 0 (thresholdSymbol 0) (Nat.zero_le _) (u 0)).mp
    exact (L.order.threshold_iff _ _).mpr h0
  | succ n =>
    apply (D.unary n (thresholdSymbol (n+1)) (by cases n <;> exact le_rfl) _).mp
    exact (L.order.threshold_iff _ _).mpr (seq n).property.2

end Prescribe

theorem Laws.prescribeOrder {M : Type} [S : lang.Structure M] [Countable M] (L : Laws M)
    {I : Type} [LinearOrder I] [Countable I] [DenselyOrdered I]
    [NoMinOrder I] [NoMaxOrder I] (t : ℕ → I) (ht : StrictMono t) :
    ∃ (_ : lang.Structure M) (L : Laws M) (e : I ≃ OrderPoint M),
      (∀ x y, Below (e x).val (e y).val ↔ x < y) ∧ ∀ i, e (t i) = L.order.point i := by
  let _ := L.order.asLinearOrder
  obtain ⟨den,mn,mx,mono⟩ := L.order.orderProperties
  obtain ⟨e,z,o⟩ := Prescribe.two (ht (Nat.zero_lt_succ 0)) (mono (Nat.zero_lt_succ 0))
  let u (i : ℕ) := (e (t i)).val
  obtain ⟨D,first,all⟩ := Prescribe.prescribe L u (congrArg Subtype.val z)
    (congrArg Subtype.val o) (fun i => by
      have a := e.strictMono (ht (Nat.lt_succ_self i))
      exact a)
  have ord (x : M) : @InOrder M S x ↔ @InOrder M D.model x := by
    simpa only [first,Equiv.refl_apply] using D.order 0 x
  let f : @OrderPoint M S ≃ @OrderPoint M D.model := Equiv.subtypeEquivRight ord
  refine ⟨D.model,D.laws L,e.toEquiv.trans f,?_,?_⟩
  · intro x y
    have a := D.below 0 (e x).val (e y).val
    rw [first] at a
    exact a.symm.trans e.lt_iff_lt
  · intro i
    exact Subtype.ext ((@OrderLaws.threshold_iff M D.model
      (@LocalLaws.order M D.model (@Laws.toLocalLaws M D.model (D.laws L))) i _).mp (all i))

/-- Every countable dense linear order without endpoints equipped with
an increasing sequence occurs as the full order sort of a countable
model of the auxiliary theory, including all the named thresholds. -/
theorem realizesOrder {I : Type} [LinearOrder I] [Countable I] [DenselyOrdered I]
    [NoMinOrder I] [NoMaxOrder I] (t : ℕ → I) (ht : StrictMono t) :
    ∃ (_ : lang.Structure ℕ) (L : Laws ℕ) (e : I ≃ OrderPoint ℕ),
      (∀ x y, Below (e x).val (e y).val ↔ x < y) ∧ ∀ i, e (t i) = L.order.point i := by
  obtain ⟨S,L,_⟩ := cofinal_model
  exact L.prescribeOrder t ht

end VCSimpler.FO.Auxiliary
