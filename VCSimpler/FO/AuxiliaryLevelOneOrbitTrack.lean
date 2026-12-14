module

public import VCSimpler.FO.AuxiliaryPreimages
public import VCSimpler.FO.AuxiliaryExactCutIso
public import VCSimpler.FO.AuxiliaryRadoWeights
public import VCSimpler.FO.AuxiliarySystemIso

/-! # One edge followed along the actual marked path -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival

variable {M : Type} [lang.Structure M] [DecidableEq M] {A : Laws M}
  {p : ℕ → M} {U V : ℕ → Finset M} {i : ℕ} {x y : M}

/-- Each level has one entire edge, or no vertices after the first undefined map.
Index i denotes level i+1. -/
structure Track (A : Laws M) (p : ℕ → M) (U : ℕ → Finset M) : Prop where
  path : MarkedPath p
  one : ∀ i, U i = ∅ ∨ ∃ b, MapClause.Listed (i+1) b (A.order.value 1) ∧ univ.image b = U i
  step : ∀ i, Step (i+1) (p (i+1)) (U i) (U (i+1))

namespace Track

variable (h : Track A p U)
include h

theorem vertex (hx : x ∈ U i) : Vertex i x := by
  rcases h.one i with e | ⟨b,hb,e⟩
  · simp [e] at hx
  rw [← e] at hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact hb.2.1 j

theorem light (hx : x ∈ U i) (hy : y ∈ U i) (ne : x ≠ y) :
    Weight i x y (A.order.value 0) := by
  rcases h.one i with e | ⟨b,hb,e⟩
  · simp [e] at hx
  rw [← e] at hx hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  exact (A.typing _ _ _ _ hb.1).light _ (A.order.threshold_value 0) 0 j 0 k ne

theorem size (u : (U i).Nonempty) : (U i).card = width (i+1) := by
  obtain ⟨b,hb,e⟩ := (h.one i).resolve_left u.ne_empty
  rw [← e,card_image_of_injective _ hb.2.2,card_univ,Fintype.card_fin]

theorem full {a : Fin (width (i+1)) → M} (inj : Function.Injective a)
    (sub : ∀ j, a j ∈ U i) : univ.image a = U i := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ => sub j)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,
    h.size ⟨_,sub (Preimages.start (i+1))⟩]

theorem read {a : Fin (i+1) → Fin (width (i+1)) → M}
    (eq : ∀ j, univ.image (a j) = U i) (u v : M) :
    Row (i+1) a u v ↔ u = A.order.value 1 ∧ v = A.order.value 1 := by
  have mem : (U i).Nonempty := by
    rw [← eq 0]
    exact ⟨_,mem_image_of_mem _ (mem_univ (Preimages.start (i+1)))⟩
  obtain ⟨b,hb,e⟩ := (h.one i).resolve_left mem.ne_empty
  exact Preimages.diagonal_row A.toLocalLaws hb a
    (fun j => by rw [← range_image,← range_image,eq,e]) u v

theorem move (live : (U (i+1)).Nonempty) :
    Moves (i+1) (p (i+1)) (U i) (U (i+1)) := by
  obtain ⟨x,hx⟩ := live
  obtain ⟨a,b,d,sub,_⟩ := (h.step i x).mp hx
  refine ⟨a,b,d,h.full (source A d).2.2 (fun j => sub (Set.mem_range_self j)),
    h.full (target A d).2.2 ?_⟩
  exact fun j => (h.step i _).mpr ⟨a,b,d,sub,Set.mem_range_self j⟩

theorem undefined {a : Fin (width (i+1)) → M} (eq : univ.image a = U i)
    (dead : U (i+1) = ∅) : transfer (i+1) (p (i+1)) a (fun _ => p (i+1)) := by
  have e : MapClause.EdgeAt (i+1) a (A.order.value 1) :=
    (h.read (a := fun _ => a) (fun _ => eq) _ _).mpr ⟨rfl,rfl⟩
  obtain ⟨y,t⟩ := (A.maps _).total _ _ _
    ⟨A.marks.typed _ _ (h.path.marked _),A.order.threshold_value _,e⟩
  by_cases k : y = fun _ => p (i+1)
  · rwa [k] at t
  have m := (h.step i _).mpr ⟨a,y,⟨t,k⟩,((sub_image a).mp (by rw [eq] : univ.image a ⊆ U i)),
    Set.mem_range_self (Preimages.start (i+2))⟩
  simp [dead] at m

end Track


end VCSimpler.FO.Auxiliary.LevelOneOrbit
