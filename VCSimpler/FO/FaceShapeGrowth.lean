module

public import VCSimpler.FO.FaceShape
public import VCSimpler.FO.FaceCompletionParent

/-! # Boundary traces of completed parts in face coordinates -/

@[expose] public section

namespace VCSimpler.FO.FacePool.Shape

open Finset Unsigned
open Unsigned.SupportGrade Unsigned.FaceCompletion Unsigned.Completion
open scoped Classical

variable {X Y G J : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq G] [LinearOrder J]
  {P Q : Stage J} {k : Keep P Q} {I H : Finset ℕ} {T U : Diagram ℕ X}
  {f : Fin P.n ↪ X} {g : Fin Q.n ↪ X} {b : Layout P f T I} {c : Layout Q g U H}
  {F : FaceFamily G Y} {s : Finset G} {E : Finset (Fin Q.n)}

/-- A placement of the completed stage suffices to identify the boundary trace. -/
theorem growth_parent_placement (grow : Growth b c k) (hist : Built k)
    (e : c.block.part E) (lt : E.card < Q.n) (p : Fin Q.n ↪ Y)
    (boundary : (univ.map k.f).map p = s.ssubsets.biUnion (pts F))
    (old : ∀ A, b.block.part A → A.card < P.n → ∃ t ⊂ s, ∃ B, (F.block t).part B ∧
      (A.map k.f).map p = B.map (F.pos t)) :
    ∃ t ⊂ s, ∃ B, (F.block t).part B ∧
      E.map p ∩ s.ssubsets.biUnion (pts F) = B.map (F.pos t) := by
  obtain ⟨A, a, sm, eq⟩ := grow.parent hist e lt
  have tr : A.map k.f = E ∩ univ.map k.f := by
    apply map_injective g
    rw [map_map, grow.points, map_inter, map_map, grow.points, b.cover]
    exact eq
  obtain ⟨t, sub, B, hB, hit⟩ := old A a sm
  exact ⟨t, sub, B, hB, by rw [← boundary, ← map_inter, ← tr, hit]⟩

/-- Transport the old carrier and all proper old parts by an ambient renaming. -/
theorem growth_parent (grow : Growth b c k) (hist : Built k)
    (e : c.block.part E) (lt : E.card < Q.n) (r : X ↪ Y)
    (boundary : (T.carrier I).map r = s.ssubsets.biUnion (pts F))
    (old : ∀ A, b.block.part A → A.card < P.n → ∃ t ⊂ s, ∃ B, (F.block t).part B ∧
      (A.map f).map r = B.map (F.pos t)) :
    ∃ t ⊂ s, ∃ B, (F.block t).part B ∧
      (E.map g).map r ∩ s.ssubsets.biUnion (pts F) = B.map (F.pos t) := by
  obtain ⟨A, a, sm, eq⟩ := grow.parent hist e lt
  obtain ⟨t, sub, B, hB, hit⟩ := old A a sm
  exact ⟨t, sub, B, hB, by rw [← boundary, ← map_inter, ← eq, hit]⟩

end VCSimpler.FO.FacePool.Shape
