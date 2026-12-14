module

public import VCSimpler.FO.AuxiliaryReadingIso

/-! # Deletion height is intrinsic to a cofinal path model

It suffices to preserve every finite reading in the forward direction.
Surjectivity on points then gives an isomorphism including all the
unsigned data, and the deletion process is intrinsic to these data.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language Finset

namespace Unsigned.Atlas

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

/-- A bijection preserving charts preserves the system they determine. -/
noncomputable def systemIso (a : Atlas X) (b : Atlas Y) (e : X ≃ Y)
    (pres : ∀ {n} {f : Fin n ↪ X} {q},
      a.chart f q → b.chart (f.trans e.toEmbedding) q) :
    System.Iso a.system b.system where
  toEquiv := e
  part B := by
    obtain ⟨k,f,q,h,C,rfl⟩ := a.piece B
    rw [map_map]
    exact (a.part_map h C).symm.trans (b.part_map (pres h) C)
  grade B := by
    obtain ⟨k,f,q,h,C,rfl⟩ := a.piece B
    rw [map_map]
    exact (b.grade_map (pres h) C).trans (a.grade_map h C).symm
  row B x := by
    by_cases hx : x ∈ B
    · obtain ⟨k,f,q,h,C,rfl⟩ := a.piece B
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      rw [map_map]
      exact (b.row_map (pres h) C i).trans (a.row_map h C i).symm
    · exact (b.system.data.outside ((mem_map' e.toEmbedding).not.mpr hx)).trans
        (a.system.data.outside hx).symm

end Unsigned.Atlas

namespace Auxiliary.Survival.Transport

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq M] [DecidableEq N] {L : Laws M} {K : Laws N}
  {p : ℕ → M} {q : ℕ → N} (e : M ≃[lang] N)
  (left : L.order.Cofinal) (right : K.order.Cofinal)
  (hp : MarkedPath p) (hq : MarkedPath q)

open scoped Classical

include e in
/-- No assumption identifying the paths is needed. -/
theorem system_isomorphic :
    Nonempty (Unsigned.System.Iso (system (l := L) left hp) (system (l := K) right hq)) := by
  have eq := (path e hp).unique hq K.order K.nodes K.marks right
  subst q
  exact ⟨Unsigned.Atlas.systemIso (atlas (l := L) left hp) (atlas (l := K) right hq)
    (points e L K) (fun h => chart e K h)⟩

include e in
theorem height_eq [Countable M] [Countable N] :
    (system (l := L) left hp).height = (system (l := K) right hq).height := by
  obtain ⟨f⟩ := system_isomorphic (L := L) (K := K) e left right hp hq
  exact f.height_eq.symm

end Auxiliary.Survival.Transport

end VCSimpler.FO
