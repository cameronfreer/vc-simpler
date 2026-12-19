module

public import VCSimpler.FO.AuxiliaryRadoWeights
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # The Rado graph on level-one edges (Proposition 3.8) -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Rado

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset FiniteClosure
open scoped Classical

variable {M : Type} [lang.Structure M]

open Prescribe in
/-- S5 at height one realizes any finite prescription of heavy weights.
The old vertices need not themselves be edges. -/
theorem prescribe (L : Laws M) {S : Set M} (fin : S.Finite) (vert : ∀ x ∈ S, Vertex 0 x)
    (f : M → M) (high : ∀ x ∈ S, Below (L.order.value 1) (f x)) :
    ∃ z, E z ∧ z ∉ S ∧ ∀ x ∈ S, Weight 0 z x (f x) := by
  let T := insert (L.order.value 2) (S ∪ f '' S)
  let P := carrier 1 T
  have small := carrier_finite L.toLocalLaws 1 ((fin.union (fin.image f)).insert (L.order.value 2))
  have cl : ClosedThrough 1 P := carrier_closed L.toLocalLaws _ _
  have sub : T ⊆ P := subset_carrier _ _
  have inc : S ⊆ P := fun _ a => sub (.inr (.inl a))
  have vals (x) (hx : x ∈ S) : f x ∈ P := sub (.inr (.inr ⟨x,hx,rfl⟩))
  have keep : ∀ x ∈ P, Retained 1 x := by
    apply carrier_retained L.toLocalLaws
    rintro _ (rfl | h | ⟨x,hx,rfl⟩)
    · exact .inl (L.order.value_mem _)
    · exact .inr (.inr ⟨0,by decide,vert _ h⟩)
    · exact .inl (L.order.typed _ _ (high x hx)).2
  obtain ⟨a,ha⟩ := Blank.exists_isolated L 1 small (L.order.value_lt (by decide : 1 < 2))
  let j : Fin (width 1) := ⟨0,by decide⟩
  let z := a j
  have ez : E z := by
    apply (edge_iff L _).mpr
    have eq : (fun _ : Fin (width 1) => z) = a :=
      funext fun k => congrArg a (Subsingleton.elim (α := Fin 1) j k)
    rw [eq]
    exact ha.listed.1
  have vz := vertex L ez
  have fresh : z ∉ P := Set.disjoint_left.mp ha.fresh (Set.mem_range_self j)
  have cross (x) (hx : x ∈ P) (vx : Vertex 0 x) : Weight 0 z x (L.order.value 2) :=
    L.weights.symm _ _ _ _ (ha.cross x hx vx j)
  have req : Request L z S f := ⟨fun x hx => cross _ (inc hx) (vert x hx),high⟩
  let Q := insert z P
  have retained : ∀ x ∈ Q, @Retained M (model z S f) 1 x := by
    rintro x (rfl|h)
    · exact .inr (.inr ⟨0,by decide,vz⟩)
    · exact keep _ h
  have mt : (@Restriction.diagram M P (model z S f) 1 Subtype.val).Matches
      (Subtype.val : P → M) := by
    refine ⟨Subtype.val_injective,fun r v => ?_⟩
    exact (unchanged z S f r.val.2 (Subtype.val ∘ v)
      (fun j e => fresh (e ▸ (v j).property))).symm
  obtain ⟨g,mg,ag⟩ := @Laws.extend_insert M M (model z S f) _ 1 P z Subtype.val L
    (by decide) (laws req) small (root cl fresh)
    (enlarged req cl fresh vz cross (sub (.inl rfl)) vals) retained fresh
    (L.order.disjoint (.vertices 0) .order (by decide) z vz) mt
  let new : Q := ⟨z,Set.mem_insert _ _⟩
  let old (x : M) (a : x ∈ P) : Q := ⟨x,Set.mem_insert_of_mem _ a⟩
  have fixed (x : M) (a : x ∈ P) : g (old x a) = x := ag ⟨x,a⟩
  have eq := Restriction.eq_diagram (h := 1) rfl mg
  refine ⟨g new,?_,?_,?_⟩
  · apply (edge_iff L _).mpr
    let t := L.order.value 1
    have ht : t ∈ P := cl.threshold 1 le_rfl _ (L.order.threshold_value 1)
    rw [← fixed (L.order.value 1) ht]
    apply (Restriction.edge_iff (n := 1) le_rfl g (fun _ => new) (old t ht)).mp
    rw [← eq]
    apply (@Restriction.edge_iff M Q (model z S f) 1 1 _ le_rfl Subtype.val
      (fun _ => new) (old t ht)).mpr
    exact (edge_iff L _).mp ez
  · intro h
    have e := mg.1 (fixed _ (inc h))
    exact fresh ((show g new = z from congrArg Subtype.val e) ▸ inc h)
  · intro x hx
    have w : @Weight M (model z S f) 0 z x (f x) := by
      change change z S f z x (f x)
      simp [change,hx]
    have pair := (Restriction.weight_iff 1 g 0 new (old x (inc hx)) (old (f x) (vals x hx)))
    rw [← eq] at pair
    have wt := (pair.mp ((@Restriction.weight_iff M Q (model z S f) 1 Subtype.val 0 new
      (old x (inc hx)) (old (f x) (vals x hx))).mpr ⟨by decide,w⟩)).2
    rwa [fixed x (inc hx),fixed (f x) (vals x hx)] at wt

def Adj (x y : M) : Prop :=
  x ≠ y ∧ ∃ u t, Weight 0 x y u ∧ Threshold 2 t ∧ (u = t ∨ Below u t)

/-- The graph on the definable set of edges. -/
def graph (L : Laws M) : SimpleGraph {x : M // E x} where
  Adj x y := Adj x.val y.val
  symm := by
    constructor
    rintro x y ⟨ne,u,t,w,ht,h⟩
    exact ⟨ne.symm,u,t,L.weights.symm _ _ _ _ w,ht,h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem extension (L : Laws M) (U V : Set M) (hu : U.Finite) (hv : V.Finite)
    (dis : Disjoint U V) (edges : ∀ x ∈ U ∪ V, E x) :
    ∃ z, E z ∧ z ∉ U ∪ V ∧ (∀ x ∈ U, Adj z x) ∧ ∀ x ∈ V, ¬ Adj z x := by
  let f (x : M) := if x ∈ U then L.order.value 2 else L.order.value 3
  have high (x : M) : Below (L.order.value 1) (f x) := by
    unfold f
    split <;> exact L.order.value_lt (by decide)
  obtain ⟨z,ez,fresh,w⟩ := prescribe L (hu.union hv) (fun x a => vertex L (edges x a))
    f (fun x _ => high x)
  refine ⟨z,ez,fresh,?_,?_⟩
  · intro x hx
    have wt := w x (.inl hx)
    rw [show f x = L.order.value 2 from ite_eq_left hx] at wt
    exact ⟨(L.weights.typed _ _ _ _ wt).2.2.1,_,_,wt,L.order.threshold_value 2,.inl rfl⟩
  · rintro x hx ⟨_,u,t,wt,ht,le⟩
    have eq := L.weights.unique _ _ _ _ _ wt (w x (.inr hx))
    rw [eq,(L.order.threshold_iff _ _).mp ht,show f x = L.order.value 3 from
      ite_eq_right (Set.disjoint_right.mp dis hx)] at le
    rcases le with a|a
    · exact (by decide : (3 : ℕ) ≠ 2) (L.order.value_injective a)
    · exact (by decide : ¬ (3 : ℕ) < 2) ((L.order.value_lt_iff _ _).mp a)

/-- The Rado extension property, in all cardinalities. -/
theorem graph_extension (L : Laws M) (U V : Set {x : M // E x}) (hu : U.Finite)
    (hv : V.Finite) (dis : Disjoint U V) :
    ∃ z, z ∉ U ∪ V ∧ (∀ x ∈ U, (graph L).Adj z x) ∧ ∀ x ∈ V, ¬ (graph L).Adj z x := by
  have di : Disjoint (Subtype.val '' U) (Subtype.val '' V) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact Set.disjoint_left.mp dis hx (Subtype.ext e ▸ hy)
  obtain ⟨z,hz,fresh,yes,no⟩ := extension L _ _ (hu.image Subtype.val) (hv.image Subtype.val) di
    (by rintro _ (⟨x,_,rfl⟩|⟨x,_,rfl⟩) <;> exact x.property)
  refine ⟨⟨z,hz⟩,?_,fun x hx => yes _ ⟨x,hx,rfl⟩,fun x hx => no _ ⟨x,hx,rfl⟩⟩
  exact fun h => fresh (h.imp (fun a => ⟨_,a,rfl⟩) (fun a => ⟨_,a,rfl⟩))

end VCSimpler.FO.Auxiliary.Rado
