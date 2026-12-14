module

public import VCSimpler.FO.AuxiliaryCutLiftConcreteMatch
public import VCSimpler.FO.AuxiliaryCutTail

/-! # Starting a matched cut on the empty block -/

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


open Exceptional

theorem initial (c : A.order.Cofinal) (d : B.order.Cofinal)
    (hp : MarkedPath p) (hq : MarkedPath q) (e : ThresholdIso A.order B.order) :
    ∃ m, Good A B c d hp hq e m ∧ m.block.size = 0 := by
  let b := BlockMatch.empty (system (l := A) c hp) (system (l := B) d hq)
  let r : Fin b.size → Run p := Fin.elim0
  let t : Fin b.size → Run q := Fin.elim0
  have hr : ∀ x, point A (r x) = b.left x := fun x => Fin.elim0 x
  have ht : ∀ x, point B (t x) = b.right x := fun x => Fin.elim0 x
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
    · exact ⟨_,.inl ⟨A.order.point j.val,rfl,rfl⟩⟩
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
    refine ⟨?_,fun s t => Align.atom c s.val.2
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
  obtain ⟨g,mg,_,right⟩ := left.fill (G := univ.image t) A B e hp hq Set.Subset.rfl cl m
    (fun x => (hf x).order) top eq (by simp [em]) (by simp [em]) (by simp [en])
  obtain ⟨_,_,_,f',car⟩ := st k (by omega)
  refine ⟨_,⟨⟨b,r,t,hr,ht,k,P,g,left,right,mg,?_,fun i hi => su i (by omega),
    fun i hi => sv i (by omega),f',car,?_⟩,rfl⟩,rfl⟩
  · intro i hi
    obtain ⟨P',l,h,_⟩ := st i (by omega)
    exact ⟨P',l,h⟩
  · simp [places_eq,em]

end Auxiliary.CutLift.Concrete

end VCSimpler.FO
