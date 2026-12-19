module

public import VCSimpler.FO.FaceLevels
public import VCSimpler.FO.FaceFamilyLabels

/-! # The geometric input for simultaneous representations

A point has finite support. A proper subblock spanning that support
meets the earlier faces in a subblock of strictly smaller support.
There is no condition here on the possible orders of departure.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset Unsigned
open scoped Classical
noncomputable section

variable {G X I Y : Type} [DecidableEq G] [DecidableEq X] [DecidableEq I] [DecidableEq Y]

structure Shape (F : FaceFamily G X) where
  size : ℕ → ℕ
  zero : size 0 = 0
  mono : StrictMono size
  padded : ∀ s, F.size s = size s.card
  parent : ∀ A, F.atlas.data.part A → A.card < size (A.biUnion F.support).card →
    F.atlas.data.part (boundaryOf F.support A) ∧
    (boundaryOf F.support A).biUnion F.support ⊂ A.biUnion F.support

namespace Shape

def pts (F : FaceFamily G X) (s : Finset G) := univ.map (F.pos s)

structure Full (q : G → I) (s : Finset G) : Prop where
  inj : Set.InjOn q (↑s)
  onto : ∀ i, ∃ g ∈ s, q g = i

structure Names (F : FaceFamily G X) (q : G → I) (Y : Type) where
  name : X → Y
  supp : Y → Finset I
  inj : ∀ s, Full q s → Set.InjOn name (↑(pts F s))
  span : ∀ x, supp (name x) = (F.support x).image q

namespace Names

variable {F : FaceFamily G X} {q : G → I} (z : Names F q Y)

def points (s : Finset G) := (pts F s).image z.name

def parts (s : Finset G) := ((pts F s).powerset.filter F.atlas.data.part).image
  (fun A => A.image z.name)

/-- The pattern key consists of the parts contained in this support. -/
def key (s : Finset G) (u : Finset I) :=
  (z.parts s).filter fun A => A.biUnion z.supp ⊆ u

omit [DecidableEq G] in
theorem mem_parts {s : Finset G} {B : Finset Y} :
    B ∈ z.parts s ↔ ∃ A ⊆ pts F s, F.atlas.data.part A ∧ A.image z.name = B := by
  simp only [parts,mem_image,mem_filter,mem_powerset,and_assoc]

end Names
end Shape
end
end VCSimpler.FO.FacePool
