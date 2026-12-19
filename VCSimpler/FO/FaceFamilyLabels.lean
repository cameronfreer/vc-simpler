module

public import VCSimpler.FO.FaceFamily

/-! # Local labels and exhaustion of the union of the faces -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceFamily

open Finset Ordinal System.LinearLabels
open scoped Classical
noncomputable section

variable {G X J : Type}

/-- The only comparisons of labels needed are along inclusions of faces. -/
structure Labels (F : FaceFamily G X) (J : Type) [LinearOrder J] where
  mark : ∀ s, Fin (F.size s) → Mark J
  valid : ∀ s, Labelled (F.block s) (mark s)
  compatible : ∀ ⦃s t⦄, s ⊆ t → ∀ x y, F.pos s x = F.pos t y → mark s x = mark t y

namespace Labels

variable {F : FaceFamily G X} [LinearOrder J] (L : F.Labels J)

theorem home (F : FaceFamily G X) (x : X) :
    ∃ i, F.pos (F.support x) i = x := by
  obtain ⟨i,_,eq⟩ := mem_map.mp ((F.mem (F.support x) x).mpr (Subset.refl _))
  exact ⟨i,eq⟩

/-- Read the mark on the smallest face containing the point. -/
def marks (x : X) : Mark J :=
  L.mark (F.support x) (home F x).choose

theorem read (s) (i : Fin (F.size s)) : L.marks (F.pos s i) = L.mark s i := by
  have sub := (F.mem s (F.pos s i)).mp (mem_map_of_mem (F.pos s) (mem_univ i))
  exact L.compatible sub _ i (home F (F.pos s i)).choose_spec

theorem labelled (s) : Labelled (F.block s) (L.marks ∘ F.pos s) := by
  rw [show L.marks ∘ F.pos s = L.mark s from funext (L.read s)]
  exact L.valid s

theorem departs (dep : ∀ s x, L.mark s x ≠ none) (x : X) : L.marks x ≠ none :=
  dep _ _

end Labels

namespace Labels

variable {F : FaceFamily (J × ℕ) X} [LinearOrder J] (L : F.Labels J)

/-- Only the labels of generators in their own singleton faces are needed. -/
def Stamped (gen : (J × ℕ) ↪ X) : Prop :=
  ∀ z, ∃ x, F.pos {z} x = gen z ∧ L.mark {z} x = some (z.1,1)

variable {L} {gen : (J × ℕ) ↪ X}

theorem Stamped.global_mark (h : L.Stamped gen) (z) : L.marks (gen z) = some (z.1,1) := by
  obtain ⟨x,e,m⟩ := h z
  rw [← e,L.read,m]

theorem Stamped.seeded (h : L.Stamped gen) (p : F.Presented gen) :
    F.atlas.Seeded L.marks :=
  p.seeded copiesAt (fun i n => h.global_mark (i,n))

end Labels

/-- Section 3 with all label hypotheses on individual finite faces. -/
theorem exhausted_of_faces [DecidableEq X] {α : Ordinal.{0}}
    {F : FaceFamily (α.ToType × ℕ) X} {gen : (α.ToType × ℕ) ↪ X}
    (L : F.Labels α.ToType) (p : F.Ambient gen) (h : L.Stamped gen)
    (dep : ∀ s x, L.mark s x ≠ none) :
    F.atlas.Seeded L.marks ∧ F.atlas.system.IsHeight α ∧ F.atlas.system.remaining α = ∅ := by
  have seed := h.seeded p.presented
  exact ⟨seed,seed.exhausted (F.legal L.labelled) (L.departs dep)⟩

end
end VCSimpler.FO.Unsigned.FaceFamily
