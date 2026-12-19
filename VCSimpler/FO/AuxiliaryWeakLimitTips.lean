module

public import VCSimpler.FO.AuxiliaryCutTips
public import VCSimpler.FO.AuxiliaryPrimeModelGraph
import Mathlib.Order.Ideal

/-! # Extending a prescribed match of whole triangles -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language TriangleGraph TriangleGraph.CutLift

variable {V : Type} {G : SimpleGraph V} {ι κ : Type}

variable {e : Center G ≃ Center G}

private theorem bound (p : TipMatch e) : ∃ n, p.Bounded n := by
  classical
  have cover {D : Set V} (fin : D.Finite) (cl : ClosedTips G D) :
      ∃ s : Finset V, D ⊆ TriangleGraph.Over G (s : Set V) := by
    let f (x : D) := (cl x.val x.property).choose
    let _ := fin.fintype
    refine ⟨Finset.univ.image f,fun x hx => ?_⟩
    obtain ⟨_,ho,t,_⟩ := (cl x hx).choose_spec
    exact ⟨f ⟨x,hx⟩,Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩,ho,t.1⟩
  obtain ⟨s,hs⟩ := cover p.leftFin p.leftClosed
  obtain ⟨t,ht⟩ := cover p.rightFin p.rightClosed
  exact ⟨_,⟨s,le_max_left s.card t.card,hs⟩,⟨t,le_max_right _ _,ht⟩⟩

/-- Start the alternating construction at the given match, retaining its tips. -/
theorem extend_tips [Countable V] {P : Tests V} (L : TriangleGraph.Laws G)
    (s : Sound G P) (t : T3 G P) (he : Respects P P e) (p : TipMatch e) :
    ∃ a : G ≃g G, ∀ x y, p.withCenters x y → a x = y := by
  let _ := Encodable.ofCountable (V ⊕ V)
  let D : V ⊕ V → Order.Cofinal (TipMatch e)
    | .inl x => ⟨{q | ∃ y, q.withCenters x y},by
        intro q
        obtain ⟨_,hq⟩ := bound q
        obtain ⟨r,h,le,_⟩ := TipMatch.forth L L s t hq (he.upTo _) x
        exact ⟨r,h,le⟩⟩
    | .inr y => ⟨{q | ∃ x, q.withCenters x y},by
        intro q
        obtain ⟨_,hq⟩ := bound q
        obtain ⟨r,h,le,_⟩ := TipMatch.back L L s t hq (he.upTo _) y
        exact ⟨r,h,le⟩⟩
  let c := Order.sequenceOfCofinals p D
  have mono : Monotone c := Order.sequenceOfCofinals.monotone _ _
  have pair {i j x y z w} (h : (c i).withCenters x y) (k : (c j).withCenters z w) :
      (x = z ↔ y = w) ∧ (G.Adj x z ↔ G.Adj y w) :=
    TipMatch.withCenters_pairs L L
      (TipMatch.withCenters_mono (mono (le_max_left i j)) h)
      (TipMatch.withCenters_mono (mono (le_max_right i j)) k)
  have hit (x : V) : ∃ y i, (c i).withCenters x y := by
    obtain ⟨i,y,h⟩ : ∃ i y, (c i).withCenters x y :=
      ⟨_,Order.sequenceOfCofinals.encode_mem p D (.inl x)⟩
    exact ⟨y,i,h⟩
  choose f hf using hit
  have bij : Function.Bijective f := by
    constructor
    · exact fun x y => (pair (hf x).choose_spec (hf y).choose_spec).1.mpr
    · intro y
      obtain ⟨i,x,h⟩ : ∃ i x, (c i).withCenters x y :=
        ⟨_,Order.sequenceOfCofinals.encode_mem p D (.inr y)⟩
      exact ⟨x,(pair (hf x).choose_spec h).1.mp rfl⟩
  exact ⟨⟨Equiv.ofBijective f bij,fun {x y} =>
    (pair (hf x).choose_spec (hf y).choose_spec).2.symm⟩,
    fun x _ h => (pair (hf x).choose_spec (j := 0) h).1.mp rfl⟩

/-- A tuple may repeat vertices, and several of its triangles may share a center.
Every tip has its partner in the tuple and its center among the named positions. -/
def Complete (G : SimpleGraph V) (x : ι → V) (j : κ → ι) : Prop :=
  ∀ i, (∃ l, x i = x (j l)) ∨ ∃ l k, Tri G (x (j l)) (x i) (x k)

def SameGraph (G : SimpleGraph V) (x y : ι → V) : Prop :=
  ∀ i k, (x i = x k ↔ y i = y k) ∧ (G.Adj (x i) (x k) ↔ G.Adj (y i) (y k))

theorem initial_tips [Finite ι] (L : TriangleGraph.Laws G) {x y : ι → V} {j : κ → ι}
    (cl : Complete G x j) (same : SameGraph G x y)
    (own : ∀ l, Owner G (x (j l))) (eq : ∀ l, (e ⟨x (j l),own l⟩).val = y (j l)) :
    ∃ p : TipMatch e, ∀ i, p.withCenters (x i) (y i) := by
  let R (a b : V) : Prop := ∃ i, ¬ Owner G (x i) ∧ x i = a ∧ y i = b
  have triangle (i : ι) (hi : ¬ Owner G (x i)) :
      ∃ l k, Tri G (x (j l)) (x i) (x k) ∧
        Tri G (e ⟨x (j l),own l⟩).val (y i) (y k) ∧ R (x k) (y k) := by
    rcases cl i with ⟨l,h⟩ | ⟨l,k,t⟩
    · exact (hi (h.symm ▸ own l)).elim
    refine ⟨l,k,t,?_,k,(tip_iff L _).mp ⟨_,_,own l,t.flip⟩,rfl,rfl⟩
    rw [eq l]
    exact ⟨(same _ _).2.mp t.1,(same _ _).2.mp t.2.1,(same _ _).2.mp t.2.2⟩
  have p : ∃ p : TipMatch e, p.rel = R := by
    refine ⟨⟨R,?_,?_,?_,?_,?_,?_⟩,rfl⟩
    · exact (Set.finite_range x).subset fun _ ⟨_,i,_,h,_⟩ => ⟨i,h⟩
    · exact (Set.finite_range y).subset fun _ ⟨_,i,_,_,h⟩ => ⟨i,h⟩
    · rintro _ ⟨_,i,hi,rfl,rfl⟩
      obtain ⟨l,k,t,_,r⟩ := triangle i hi
      exact ⟨_,_,own l,t,_,r⟩
    · rintro _ ⟨_,i,hi,rfl,rfl⟩
      obtain ⟨l,k,_,t,r⟩ := triangle i hi
      exact ⟨_,_,(e ⟨_,own l⟩).property,t,_,r⟩
    · rintro _ _ ⟨i,hi,rfl,rfl⟩
      obtain ⟨l,_,t,u,_⟩ := triangle i hi
      exact TipMatch.center_iff L L ⟨_,own l⟩ t.1 u.1
    · rintro _ _ _ _ ⟨i,_,rfl,rfl⟩ ⟨k,_,rfl,rfl⟩
      exact same i k
  obtain ⟨p,hp⟩ := p
  refine ⟨p,fun i => ?_⟩
  rcases cl i with ⟨l,h⟩ | ⟨l,k,t⟩
  · exact .inl ⟨⟨_,own l⟩,h,((same _ _).1.mp h).trans (eq l).symm⟩
  · right
    rw [hp]
    exact ⟨i,(tip_iff L _).mp ⟨_,_,own l,t⟩,rfl,rfl⟩

end VCSimpler.FO.Auxiliary.PrimeModel
