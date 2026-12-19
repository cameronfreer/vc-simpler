module

public import VCSimpler.FO.AuxiliaryAgeLimit

/-! # From isolated realized tuple types to the weak limit property -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.AgeProof

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TriangleGraph TriangleGraph.CutLift
open scoped TriangleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}



/-- Isolation among tuples in the model suffices. -/
def IsolatedTuples (G : SimpleGraph V) : Prop :=
  letI := HubFormulas.model G
  ∀ n (x : Fin n → V), ∃ φ : HubFormulas.lang.Formula (Fin n), φ.Realize x ∧
    ∀ y : Fin n → V, φ.Realize y → ∀ ψ : HubFormulas.lang.Formula (Fin n),
      ψ.Realize x ↔ ψ.Realize y

private structure Pair (G : SimpleGraph V) where
  size : ℕ
  x : Fin size → V
  y : Fin size → V
  agree : letI := HubFormulas.model G
          ∀ ψ : HubFormulas.lang.Formula (Fin size), ψ.Realize x ↔ ψ.Realize y

namespace Pair

private def rel (p : Pair G) (a b : V) := ∃ i, p.x i = a ∧ p.y i = b

private instance : Preorder (Pair G) := Preorder.lift rel

private def flip (p : Pair G) : Pair G :=
  ⟨_,p.y,p.x,fun ψ => (p.agree ψ).symm⟩

private theorem forth (iso : IsolatedTuples G) (p : Pair G) (a : V) :
    ∃ q : Pair G, (∃ b, q.rel a b) ∧ p ≤ q := by
  let := HubFormulas.model G
  let x := Fin.snoc (α := fun _ => V) p.x a
  obtain ⟨φ,hφ,unique⟩ := iso _ x
  let f : Fin (p.size+1) → Fin p.size ⊕ Unit := Fin.lastCases (.inr ()) Sum.inl
  let ψ := Formula.iExs Unit (Formula.relabel f φ)
  have eq (v : Fin p.size → V) (z : Unit → V) :
      Sum.elim v z ∘ f = Fin.snoc (α := fun _ => V) v (z ()) := by
    funext i
    cases i using Fin.lastCases <;> simp [f]
  have hx : ψ.Realize p.x := by
    rw [Formula.realize_iExs]
    refine ⟨fun _ => a,?_⟩
    rw [Formula.realize_relabel,eq]
    exact hφ
  obtain ⟨z,hz⟩ := Formula.realize_iExs.mp ((p.agree ψ).mp hx)
  rw [Formula.realize_relabel,eq] at hz
  let y := Fin.snoc (α := fun _ => V) p.y (z ())
  refine ⟨⟨_,x,y,unique y hz⟩,⟨z (),Fin.last _,by simp [x],by simp [y]⟩,?_⟩
  rintro _ _ ⟨i,rfl,rfl⟩
  exact ⟨i.castSucc,by simp [x],by simp [y]⟩

private theorem back (iso : IsolatedTuples G) (p : Pair G) (b : V) :
    ∃ q : Pair G, (∃ a, q.rel a b) ∧ p ≤ q := by
  obtain ⟨q,⟨a,i,u,v⟩,le⟩ := forth iso p.flip b
  refine ⟨q.flip,⟨a,i,v,u⟩,?_⟩
  rintro x y ⟨j,h,k⟩
  obtain ⟨t,e,d⟩ := le y x ⟨j,k,h⟩
  exact ⟨t,d,e⟩

private theorem automorphism [Countable V] (iso : IsolatedTuples G) (p : Pair G) :
    ∃ σ : G ≃g G, ∀ i, σ (p.x i) = p.y i := by
  let := HubFormulas.model G
  let _ := Encodable.ofCountable (V ⊕ V)
  let D : V ⊕ V → Order.Cofinal (Pair G)
    | .inl x => ⟨{q | ∃ y, q.rel x y},fun q => forth iso q x⟩
    | .inr y => ⟨{q | ∃ x, q.rel x y},fun q => back iso q y⟩
  let c := Order.sequenceOfCofinals p D
  have mono : Monotone c := Order.sequenceOfCofinals.monotone _ _
  have hit (x : V) : ∃ y i, (c i).rel x y :=
    by obtain ⟨i,y,h⟩ : ∃ i y, (c i).rel x y :=
         ⟨_,Order.sequenceOfCofinals.encode_mem p D (.inl x)⟩
       exact ⟨y,i,h⟩
  choose g hg using hit
  have compare {i j x y z t} (h : (c i).rel x y) (k : (c j).rel z t) :
      (x = z ↔ y = t) ∧ (G.Adj x z ↔ G.Adj y t) := by
    obtain ⟨a,rfl,rfl⟩ := mono (le_max_left i j) x y h
    obtain ⟨b,rfl,rfl⟩ := mono (le_max_right i j) z t k
    let q := c (max i j)
    exact ⟨(HubFormulas.realize_eq G q.x a b).symm.trans
      ((q.agree _).trans (HubFormulas.realize_eq G q.y a b)),
      (HubFormulas.realize_edge G q.x a b).symm.trans
      ((q.agree _).trans (HubFormulas.realize_edge G q.y a b))⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      exact (compare (hg x).choose_spec (hg y).choose_spec).1.mpr e
    · intro y
      obtain ⟨i,x,h⟩ : ∃ i x, (c i).rel x y :=
        ⟨_,Order.sequenceOfCofinals.encode_mem p D (.inr y)⟩
      exact ⟨x,(compare (hg x).choose_spec h).1.mp rfl⟩
  refine ⟨⟨Equiv.ofBijective g bij,fun {x y} =>
    (compare (hg x).choose_spec (hg y).choose_spec).2.symm⟩,?_⟩
  intro i
  have h : (c 0).rel (p.x i) (p.y i) := ⟨i,rfl,rfl⟩
  exact (compare (hg _).choose_spec h).1.mp rfl

end Pair

theorem weak_of_isolated [Nonempty V] [Countable V] (m : Models G) (iso : IsolatedTuples G) :
    GraphAge.WeaklyHomogeneous G ∧ WeakExtension G := by
  apply weak_of_orbits m
  intro n x _
  obtain ⟨φ,h,unique⟩ := iso n x
  exact ⟨φ,h,fun y hy => Pair.automorphism iso ⟨n,x,y,unique y hy⟩⟩

end VCSimpler.FO.Auxiliary.AgeProof
