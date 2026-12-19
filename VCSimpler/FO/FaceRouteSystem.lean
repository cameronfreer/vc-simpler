module

public import VCSimpler.FO.FaceRouteQuotient
public import VCSimpler.FO.FaceRouteDescent
import VCSimpler.FO.FaceRouteValid
import VCSimpler.FO.FaceRouteComplete
import VCSimpler.FO.FaceRouteRows

/-! # Identification with the actual survivor system

The entire face on a finite set of generators is a chart of the
ambient path model. This suffices to compare any finite set of points.
Only surjectivity needs the birth ordinals.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {G X M : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)]
  [lang.Structure M] [DecidableEq M]
  (f : Base G ↪[lang] M) (h : L.Placed) (l : Laws M)

/-- Read all faces using the same choice of run for each point. -/
theorem route_chart (s : Finset G) :
    Auxiliary.Survival.Chart ((F.pos s).trans (pointEmbedding f h l)) (F.block s) := by
  obtain ⟨a,va⟩ := L.eventually_face_entries s
  obtain ⟨b,vb⟩ := carried_complete f h l s
  obtain ⟨c,vc⟩ := carried_read f h l s
  choose k hk using fun j => representative_tail f h l (F.pos s j)
  refine ⟨F.adm s,representative f h l ∘ F.pos s,fun _ => rfl,
    max (max a b) (max c (univ.sup k)),fun i le => ?_⟩
  have ab := max_le_iff.mp le
  have ha := Nat.le_succ_of_le (max_le_iff.mp ab.1).1
  have hb := Nat.le_succ_of_le (max_le_iff.mp ab.1).2
  have hc := Nat.le_succ_of_le (max_le_iff.mp ab.2).1
  let D : PathStep.Block l (i+1) (F.block s) :=
    ⟨carried f L (i+1) ∘ F.pos s,carried_valid f (L := L) (s := s) (va _ ha).1,
      vb _ hb,vc _ hc⟩
  exact ⟨_,Scheduled.decoding D,UnsignedCode.Embedding.refl _ (F.adm s).laws.whole,
    fun x => ⟨x,rfl⟩,fun x => (hk x i
      ((le_sup (f := k) (mem_univ x)).trans (max_le_iff.mp ab.2).2)).symm⟩

variable [DecidableEq (Point l (route f))] (co : l.order.Cofinal)

theorem compare_face (A : Finset X) :
    let s := (system (l := l) co (marked_route f h)).data
    let g := pointEmbedding f h l
    (F.atlas.data.part A ↔ s.part (A.map g)) ∧
    s.grade (A.map g) = F.atlas.data.grade A ∧
    ∀ x, s.row (A.map g) (g x) = F.atlas.data.row A x := by
  obtain ⟨B,sub⟩ : ∃ B, A ⊆ univ.map (F.pos B) := ⟨_,F.cover A⟩
  let R := atlas (l := l) co (marked_route f h)
  have chart : R.chart ((F.pos B).trans (pointEmbedding f h l)) (F.block B) :=
    route_chart f h l B
  obtain ⟨C,_,eq⟩ := subset_map_iff.mp sub
  let g := pointEmbedding f h l
  dsimp only
  rw [eq,map_map]
  refine ⟨(F.atlas.part_map (F.chart B) C).symm.trans (R.part_map chart C),
    (R.grade_map chart C).trans (F.atlas.grade_map (F.chart B) C).symm,?_⟩
  intro x
  by_cases hx : x ∈ C.map (F.pos B)
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact (R.row_map chart C j).trans (F.atlas.row_map (F.chart B) C j).symm
  · rw [← map_map]
    exact (R.data.outside ((mem_map' g).not.mpr hx)).trans (F.atlas.data.outside hx).symm

/-- A cofinal extension in which moves away from the seed decrease
birth ordinals has exactly the prescribed survivor system. -/
def routeIso {d : M → Ordinal.{0}} (D : Descends (route f) (Set.range f) d) :
    Unsigned.System.Iso F.atlas.system (system (l := l) co (marked_route f h)) where
  toEquiv := Equiv.ofBijective (pointEmbedding f h l)
    ⟨(pointEmbedding f h l).injective,pointEmbedding_onto f h l D.hit⟩
  part A := (compare_face f h l co A).1
  grade A := (compare_face f h l co A).2.1
  row A := (compare_face f h l co A).2.2

end
end VCSimpler.FO.FacePool.Levels
