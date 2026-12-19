module

public import VCSimpler.FO.FaceFamilyAtlas

/-! # Deletion witnessed by the singleton cells of finite faces -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceFamily

open Finset Ordinal UnsignedCode System.LinearLabels SupportGrade
open scoped Classical

variable {G X J : Type} (F : FaceFamily G X)

/-- A local presentation of the grade table of each nonsingleton face.
No activity or grade estimate is required for the remaining pieces. -/
def Presented (gen : G ↪ X) : Prop :=
  ∀ s : Finset G, 1 < s.card →
    ∃ (ι : Type) (_ : DecidableEq ι) (D : Diagram ι (Fin (F.size s))) (I : Finset ι),
      D.Ideal I ∧ (F.block s).grade = D.grade I ∧
      ∀ z ∈ s, ∃ j ∈ I, D.pred j = ∅ ∧
        ∃ x, D.cell j = {x} ∧ F.pos s x = gen z

variable {F} {gen : G ↪ X}

/-- Pick a finite set of generators in a single round. Distinct points
force different singleton cells, irrespective of the indexing of the diagram. -/
theorem Presented.seeded [LinearOrder J] {l : X → Mark J}
    (h : F.Presented gen) (copies : J → ℕ ↪ G)
    (stamp : ∀ i n, l (gen (copies i n)) = some (i,1)) :
    F.atlas.Seeded l := by
  intro i m
  let s := (range (m+2)).map (copies i)
  have sz : s.card = m+2 := by simp [s]
  obtain ⟨ι,dec,D,I,ideal,grade,seed⟩ := h s (by omega)
  have atPoint (z : ↥s) := seed z z.property
  choose pick hp zero x cell point using atPoint
  have inj : Function.Injective pick := by
    intro u v eq
    have e : x u = x v := singleton_inj.mp
      ((cell u).symm.trans ((congrArg D.cell eq).trans (cell v)))
    exact Subtype.ext (gen.injective
      ((point u).symm.trans ((congrArg (F.pos s) e).trans (point v))))
  let a : ↥s ↪ ι := ⟨pick,inj⟩
  refine ⟨_,F.pos s,F.block s,F.chart s,ι,dec,D,I,univ.map a,ideal,grade,?_,?_,?_⟩
  · intro j hj
    obtain ⟨z,_,rfl⟩ := mem_map.mp hj
    exact hp z
  · simp [sz]
  intro j hj
  obtain ⟨z,_,rfl⟩ := mem_map.mp hj
  refine ⟨zero z,x z,cell z,?_⟩
  obtain ⟨n,_,eq⟩ := mem_map.mp z.property
  rw [point,← eq,stamp]

variable [DecidableEq X]

/-- The order type is exact and the last remainder is empty. Legality
and total departure are tested inside the finite blocks alone. -/
theorem Presented.exhausted {α : Ordinal.{0}} {l : X → Mark α.ToType}
    (h : F.Presented gen) (copies : α.ToType → ℕ ↪ G)
    (stamp : ∀ i n, l (gen (copies i n)) = some (i,1))
    (lab : ∀ s, Labelled (F.block s) (l ∘ F.pos s))
    (dep : ∀ s x, l (F.pos s x) ≠ none) :
    F.atlas.system.IsHeight α ∧ F.atlas.system.remaining α = ∅ :=
  (h.seeded copies stamp).exhausted (F.legal lab) (F.all_marked dep)

/-- The generators of §3, with the second coordinate indexing each round. -/
def copiesAt (i : J) : ℕ ↪ J × ℕ :=
  ⟨fun n => (i,n),fun _ _ e => congrArg Prod.snd e⟩

theorem exhausted {α : Ordinal.{0}} {A : FaceFamily (α.ToType × ℕ) X}
    {points : (α.ToType × ℕ) ↪ X} {l : X → Mark α.ToType}
    (h : A.Presented points) (stamp : ∀ z, l (points z) = some (z.1,1))
    (lab : ∀ s, Labelled (A.block s) (l ∘ A.pos s))
    (dep : ∀ s x, l (A.pos s x) ≠ none) :
    A.atlas.system.IsHeight α ∧ A.atlas.system.remaining α = ∅ :=
  h.exhausted copiesAt (fun i n => stamp (i,n)) lab dep

end VCSimpler.FO.Unsigned.FaceFamily
